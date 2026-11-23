#pagebreak()
= 实现差异与可信边界

形式化修正已并入 `hybrid-qcp-semantics.typ` 主体。本附录只保留涉及实际实现或可信接口的事项；旧 R 编号仅用于对应历史记录，旧版全文保存在 `records/formal-sync-20261101/soundness-rule-amendments-20261031-before.typ`。

== R5／R6：updater 调用边界与 trace 对照

*此前的过期 NL 是 trace 对照，不能作为正常 updater 出错的证据。* `main/SymExec/SymExec/FuncCall.c:1917–1926` 将 caller 的 NL 交给后续 updater 整理。下面程序在 `updater=trace, checker=off` 下，调用后仍含 NL `The current value of *p is seven.`；同程序使用 `codex-personal / gpt-5.6-sol` 时，调用后 NL 已改为 `The current value of *p is nine.`，与 `store(p,9,...)` 一致。两次返回值均为 9；checker 均关闭，最终均未报告验证通过。

```c
void set(int *p)
/*@ Require undef_data_at(p,int) Ensure data_at(p,int,9) */;
int f(int *p)
/*@ Require data_at(p,int,7)
    && NL("The current value of *p is seven.") Ensure emp */
{ set(p); return *p; }
```

正常启用 updater、路径可达且有 NL 工作时，本次实际观察到：

+ *函数调用返回：* 调用 updater，再进入后继语句。
+ *Inv 建立循环头：* 调用 updater，固定用户声明的部分，整理携带事实；补全后的不变式缓存为进入／保持 VC 的固定目标。
+ *Inv Assert 建立循环头：* 不调用模型，替换为声明的完整目标 NL，记录状态为 preserved。
+ *Inv／Inv Assert 退出循环：* 条件假分支经 `HybridRecordBranchPaths` 调用 updater；这与建立循环头是两个位置。实际输出将“x 非负”细化为“x 至少为 1”。
+ *完整 Assert 切分点：* 不调用模型，清除旧 NL 并安装声明目标，记录为 preserved；后续语句照常更新。

`HybridCompleteLoopNL`（`middle_end/SymExecutor.c:3784`）清空循环目标的 optimistic heap；`HybridMetaRecordStep`（`middle_end/HybridState.c:5061`）跳过完整检查点的模型改写；`HybridRecordBranchPaths`（`middle_end/SymExecutor.c:6636`）处理循环条件分支更新。

完整 Assert 不需要靠 updater 建立 soundness：必须检查冻结 PRE 蕴含声明目标，再在目标的抽象状态继续。Inv Assert 则检查进入目标、体执行后的保持，并用固定不变式与退出条件构造出口；不能让 updater 改弱待证目标。普通调用可以将旧 NL 作为 updater 输入，但必须在作为新状态的证明前提之前失效或重新建立。主体采用先失效的保守策略；正常 updater 正确重建后态也是可行策略，仍须满足显式 updater_sound 接口。

本次四个正常例子共完成 22 次 gpt-5.6-sol updater 请求，另有一次 trace 对照；样例不能证明模型对任意输入可靠。输入、模型回复、事件／调用次数和 JSON 见 `records/updater-boundaries-20261101/`；原 trace 材料保留在 `records/implementation-audit-20261101/call-stale-nl/`。

== R8：分配事实与契约接口（已修复，2026-11-01）

旧实现把指针单元里保存的值当成存活对象，并通过 `--allocation-functions` 给所有返回分支添加非空／分离事实。例如参数槽里保存 q，并不证明 q 指向存活对象；新分配结果可以等于这个尚未分配的地址。旧代码却能把下例错误地证明为总是返回 1：

```c
int *make(void)
/*@ Require emp Ensure Fresh(__return,sizeof(int))
    && undef_data_at(__return,int) */;
int f(int *q) /*@ Require emp Ensure __return == 1 */
{ int *r = make(); return r != q; }
```

现已删除函数名注册、存储值推断和由字段块扩大出的父对象范围。事实只来自调用前普通堆／乐观堆中实际有存活证据的存储范围；空数组不提供正宽度区域，带缺口数组的外包区间不作为存活证据；两堆仍允许重叠。上例现在验证失败；若 Require 提供 q 的实际存储权限，才有依据排除 r==q。

`Fresh(p,n)` 是正向 Ensure 分支的二状态分配效果：正宽度、非空、新区域在本次入口未分配且出口存活，并保持旧分配域；不指定内容，也不代替空间权限。外部声明作为通常的可信契约，内部函数必须证明该效果。`return old_argument` 不能证明 Fresh；调用分配器并初始化新对象的包装函数可以。无须额外注册，也不限制函数必须无参数或效果基址必须为返回值。

可空分配写为 `Ensure (__return==0 && emp) || (Fresh(__return,sizeof(int)) && undef_data_at(__return,int))`。两个分支共享原有 DNF／量词实例化过程，空分支没有成功分配事实。内部证书相对函数入口组合；无法证明保持分配域的普通调用和循环切点会遗忘证书，因此不会把“刚才分配的新对象”无条件当成“本函数入口时不存在的对象”。这种遗忘可能造成验证不完备，但不会制造证明。

Coq 已增加 `FreshContract`／`FreshContractExamples`，证明效果产生的事实、入口证书组合、可空守卫和旧存储值反例；`FiniteMixedCalls.allocator_effect` 及实际调用 facts 已接入可空接口。完整源定理仍为 `hybrid_qcp_source_cps_soundness`，没有以内部 Fresh oracle 替代原证书检查。逻辑单元与 C 字节布局、解析／编码器整体对应仍是公开的实现可信边界；内核通过不能代替这项对应证明。

当前修复、真实运行输入／JSON、回归结果、全量 Coq 日志及哈希见 `records/r8-fresh-contract-20261101/`。旧错误选项下的历史复现保留在 `records/implementation-audit-20261101/allocator-registered/`，不作为修复后结果。

== 2026-11-03 原生字段快捷规则的最小修正

原生旧规则在两项 eligible scalar field 的 field ID 不同时直接返回 disjoint，未检查结构声明身份；恢复目标相应可能为 True。合法 union common initial sequence 使不同结构字段共享地址，因此该原生扩展会留下旧 H? 或 H。旧代码、二进制及反例保留在 `records/program-point-20261103/pending-layout-alias-20261103/before-source/` 与同目录 before 记录，不覆盖原始证据。

此前仅对同一结构声明、无可见 union 祖先的字段沿用 C0 object-field identity；后续字节范围修正已移除这项捷径，未知关系的基址必须有明确 byte apart 义务，不能只靠字段不同或基址不等。原 PRE 已知的重叠及恢复目标反驳仍禁止恢复，不能使用新 NL 补造证据。同基址正常字段、分离 owned frame、明确区间及充分 Fresh 的保留回归继续通过；旧的过度保守失败和后续依赖捷径的错误期待均留痕。

新增 DelayedFrameRetention 的等地址覆盖引理只认证 logical-slot 世界中的旧值失效；compiler／ABI／地址标准化、原生与 typed object 模型的一般对应仍未完成。主体和 soundness 文档同步说明此边界，全量内核证据以新 alias 记录中的原始审计为准。

== R12：真实 checker／updater 尚未获得接口证明

最终 Coq 定理显式要求 checker 接受蕴含冻结 VC 有效、NL 的 locality／demand 正确、启用的 precision 认证可靠、updater 输出在真实后状态成立；外部过程还须满足声明契约、前缀安全及相应分配效果。`Closed under the global context` 不会消除这些定理前提。

`main/scripts/run_symexec.py` 默认 updater 开启、checker 关闭；完成执行不表示验证通过。实现将普通外部 updater 结果标为 `updated-derived-untrusted`，该标签本身不是正确性证书。真实 LLM、VC 编码器和 C/Python 前端尚未证明满足上述接口，也未证明与 Coq 检查器等价。

其他已并入主体的规则已有部分实现防护：匹配显式移除、缓存逐项消费及别名失效、imprecise Require 遗忘旧堆、未绑定名字拒绝、结构字段取地址。本次审读没有复现这些防护中的对应错误接受；也没有因此证明其一般实现正确。实际 `PS_wi` 路径拒绝 NL，接受范围比形式化混合 rewrite 小。

== 独立实现限制与测试结果

局部数组 `int a[2]; a[1]=8; return a[1];` 在退出清理时报 `Fail to Remove Memory Permission of a`，对应 `middle_end/StateDef.c:684–721`。这是误拒绝／实现限制，不是错误程序被证明正确。

2026-11-01 对 `main/` HEAD `e1ebd1c2825f9a54a6f657d13c89f8662bee90cb` 的审读重建了 symexec。9 个相关 CTest 目标中 7 个通过：hybrid_consume_context、gradual_memory_semantics、hybrid_failure_vc、hybrid_call_require、hybrid_core_semantics、hybrid_loop_evidence、verification_status。其余两个失败：optimistic_heap 重建后仍在 consume_test 的 `ret != NULL` 断言失败；hybrid_which_implies 指向不存在的脚本。日志保留在 `records/implementation-audit-20261101/`，生产代码未修改。

updater 边界复测另运行 4 组回归：hybrid_loop_evidence 通过，hybrid_scope_updates、hybrid_partial_inv、hybrid_assert_semantics 有断言失败，详情见 `updater-boundaries-20261101/regression.log`。未将这些失败归因为“完整检查点少调用 updater”，也未宣称此次实现测试全部通过。

六组观察可通过以下命令重现；脚本的 PASS 仅表示记录的现象重现，不表示实现 sound。

```text
python3 formalproof/records/implementation-audit-20261101/reproduce.py
```

2026-10-31 的 987 个正式 Coq 模块及独立 coqchk 审计保留在 `records/audit-987/`，后续文档编辑未修改 Coq 源码。形式化已同步主体，旧审计中的文档哈希属于当时版本。历史重复审计及旧检查点的存放位置见 `records/INDEX.txt`。


原生分支调度补充（2026-11-04）：原 `BranchCPS.branch` 串行传递 ledger；fork 不能据此假设任意 continuation 忽略 ledger。新增 `fork_branch` 让两侧从同一冻结入口 ledger 独立计算，连接全部 worker 义务后执行原 combine；分别证明真／假侧安全。`NativeBranchScheduling.v` 不修改原分支规则，不以原生 PID／hash 公理化源状态，也不将两侧 heap 合取为一份所有权；C／OS 与逻辑的完整表示对应仍待证明。


传递函数体依赖补充（2026-11-04）：原 caller 复用规则要求当前 callee interfaces；直接函数体版本相同不满足其传递证明前提。新增 `TransitiveImplementationDependencies.v` 的有限调用图闭包、后代变更使祖先失效及全工作未证结论，并以不变转发模板／改变 helper 的语义反例说明原因。原规则保持；Typst 主体“传递的函数体证明依赖”同步了闭包、原生名称遮蔽和未解析外部调用的接口限制。

空作用域退出补充（2026-11-04）：旧 fragment 路径即使退出层无任何绑定且状态不变，也发起 NL updater 请求。优化仍先刷新片段并执行清理，只在全部退出层无 defined/given、存在量词列表原样且无 pending/effects/barrier 的精确空事件情形保留 NL。`FragmentComposition.v` 的五条闭合结论直接使用既有空 leave_stack_cps 和 concrete_leave_stack，证明无 leave oracle 也保持计算、world、state／log 及任意原 NL。非空生命周期不能由此跳过更新，也不删除原生 VC 或将 H? 升为 H；C scope 元数据与逻辑空事件的完整表示对应仍未由此证明。

独立路径 updater 调度补充（2026-11-04）：原单路径外部调用规则保持。新增 `NativeBranchScheduling.v` 的唯一 ticket／完成列表排列不变性、原顺序全路径收集、完整 request 绑定、缺失保留失败、固定可靠 updater 的当前事实及串行转换对应，以及资源／VC 不变结论。请求先启动但仍按原路径顺序应用；绑定不充当模型语义可靠性证明。native guard、全环境与 request 的表示、OS 清理及完整跨 frontier 调度仍需单独对应。

生命周期原生对应修正（2026-11-04）：旧清理以“移除 H?”充当正式所有权消费，并漏掉 pure 别名的已结束资源。三个原生反例均保留。源 ScopeExitCPS 的 consume_storage 规则保持；原生现明确 formal frame／条件性权限，仅后者需要两种 heap 的别名失效，未知 collateral 通过本事件原 PRE 的 FrameRetention 恢复。旧候选在进入 scope 清理时退休，新候选不再在 updater 准备阶段被清空。`DelayedFrameRetention.v` 的八条 release／别名／原 PRE／H/H?／入口 Fresh 结论及 Typst 主体同步了逻辑 slot 与 C 对象范围／身份的剩余接口；没有加入公理或把模型 disjoint 判定当作证明。

只读表达式更新补充（2026-11-04）：旧 fragment 在普通无调用条件读取后仍询问 updater。原 C 求值／VC 规则保持，guard 通过时用 `preserved-read-only-expression` 仅保留当前 NL。原生 Cexpr 丢弃 qualifiers，故 parser 曾见 volatile 时保守禁用此优化。`NoUpdaterProjection.v` 的七条新增结论直接使用同 world 的原 evaluator，并保留读取和条件组合义务；没有把字符串比较公理化为 NL 语义，也不把读取缓存视为实际 world mutation。完整原生表示对应仍是接口。

编辑后缀续算补充（2026-11-04）：旧严格版本匹配续算规则保持，新增显式单 checkpoint 的 edit 4 路径。仅接纳未执行、未翻译、同级直线尾部 signed int32 赋值的等宽非负十进制常量变化；原生先对全部私有输入与 raw AST 准备并校验整个 delta，再共同提交。旧 pending／FrameRetention 不跨版本迁移。新增 guard 的测试曾发现 AFTER 记录发生在 StateMachine 替换 pre 槽之前，旧 wrapper 已被 PSExec 消费；现用真实 current post 检查该节点，枚举其他活跃槽，释放后读取已由 ASAN 回归覆盖。ContinuationReuse 的六条结论保留真实 cut、fresh、旧 VC 与 continuation，执行新 residual；安全仍要求当前语义下的 cut 模型及最终 VC 有效，不把旧源码证书重标为新版本，也不声称已证明原生字节／AST／栈的整个 refinement。

同 world 部分 NL 断言修正（2026-11-04）：原部分完成可在 updater 之前丢失旧 NL frame；原目标及其 frozen-PRE 义务保持，现仅在实际 AST bindings／资源多重集不变时保留旧事实并附加新 NL，step／point 同步修正，fragment 省去冗余询问。新目标不倒灌为 PRE；原 H/H?、多重性、路径／证明债务保持，gradual 仍清空 NL。NoUpdaterProjection 新增八条闭合结论描述实际同 world checkpoint primitive，假目标必须由原 PRE 的独立 VC 证明。初期对 NL-only 的分类误用 user_has_pure（它也对 NL 返回 true），现于原 AST 消费前保存独立 NL-only 标记；双分支诊断还保留旧目标×输入的四项保守组合，不能把它悄悄缩成两项。完整原生表示对应、一般 partial DNF 与循环摘要重复等缺口仍保留。

写前读取绑定补充（2026-11-04）：原生以语句入口冻结 pending，会拒绝只在地址／右值读取中新产生的 H? 或地址符号。现未放宽这些守卫；PreWriteReadPrefix 新增十二条闭合结论，将实际 AssignmentCPS 的写入前缀分离，保留原 read／safety VC，证明实际读取得到的同 world 模型与延伸绑定。保留义务冻结于此 cut，不能以写后新 NL 或任意重选 fresh 值证明；同一实际地址的后续覆盖仍禁止恢复。新增模块不授权原生使用写后快照；完整写前捕获／依赖／路径与表示对应仍待接入。

写前读取的原生接入（2026-11-04）：先在单一 scalar = 的直线纯操作数前缀上记录其原 witness／safety 桥接义务，再于 WriteMem 之前冻结 native entry／cut、逻辑 ID／绑定及既有依赖；候选保存独立深拷贝而非由 JSON 导入状态。原 PRE 足够的旧候选继续旧冻结规则；新增观察可由该 cut 生成仍未证的 FrameRetention，全部效果、别名、scope、tier 与版本检查保持，写后新 NL 不倒灌。原生 C AST／类型／地址／fresh／solver／effect trace 的完整表示对应仍是未完成工作，不能把这一步的测试或语法守卫说成已完成该证明。

多输入前缀补充（2026-11-04）：此前 singleton 全输入限制未覆盖实际向量合流点；现逐输入执行纯操作数前缀，保持全部 alternatives 与独立 witness。检查发现只收集 provisional 桥接会漏手动 safety，合流重建 proof ID 又会使前缀引用悬空；现为冻结义务（包括 NL 检查）保留身份和原依赖，并用各 witness 自身 NL／location 记录。PreWritePrefixPaths 的七条闭合结论覆盖 all-required-inputs 的入口和 worker VC 保持、真实 receipt、逐成员 cut 与失败义务不隐藏；不声称证明了 native 剪枝、元数据或完整表示对应。

符号效果衔接（2026-11-04）：旧 retention_vc 对具体 list memory_event 的点态定理保持。原生地址含符号，必须在冻结 VC 的同一 rho 下解释候选与完整效果，不能把某 rho0 的写地址提前固定后用于所有 rho；新增 SymbolicFrameRetention 保留常函数特例并给出非空 PRE 的闭合反例。SymbolicPrefixPaths 从实际 CPS 答案构造当前符号写、保留原读取／safety 日志，全部输入成功及原 VC 有效时导出同 cut 绑定的成员恢复；不另给 FrameRetention 前提，不以写后 NL 自证。二十一项源结论不替代实际 effect trace、新符号扩展及 C 字节／类型／allocator／原生表示对应；这些义务继续公开保留。

原生字节范围修正（2026-11-04）：旧同 struct 不同 field ID 对未知基址直接返回分离，同 field ID 又以基址不等代替区间分离，可能无条件保留旧 H／H?。原始诊断及新测试在冻结旧运行时的失败均保留。现写入／消费失效和 FrameRetention 统一采用编译器半开字节范围；unknown／遗漏不恢复，disjoint 仍需原 PRE 义务。保持原不确定输入，并添加已证明区间／同基址／实际旧目标 Fresh 的正例；仅 Fresh 于邻近字段不证明整个对象与目标分离。ByteFrameRetention 十三条闭合结论给出真实跨度字节到 typed trace 的显式投影、H／H? 冻结恢复、observed cell 目标对应、绑定扩展稳定性和反例；布局／解码／实际 trace 与 allocator generation 的本机对应继续为未完成接口。

冻结证明账本修正（2026-11-04）：普通 FrameRetention 仅记录 provisional B，遗漏 PRE 已携带的手动安全和 NL 检查；NL 模板合流还会用空依赖覆盖现场前驱，legacy 文本相同的不同路径可能共享原 O／B 身份。现对冻结续算捕获全部已冻结 O 前驱并保留旧 B 引用，首次绑定 NL 模板／实际函数出口时补齐现场依赖；未来模板／完成出口不进入前驱集合。live B 含实际路径，O 首次由 native PRE／POST／aliases／trace／source 绑定，冻结副本运输保留原身份。原反例和图检查留存；未新增源推理规则、Coq 公理或证明升级，原始 VC 仍全部需要有效。原生图与源语义的完整对应仍是接口；元数据修正及图回归不作该对应的内核证明。

依赖图外层拒绝补充（2026-11-04）：查询／缓存／普通 launcher 对 raw native 引用重算结构图，按任务隔离身份，保留观察及公共前缀副本。缺失引用、冲突身份、歧义别名、错误 coverage 或环不再获得完成／成功缓存；即使改写缓存文件哈希及 valid 标志也会重新检查。legacy 模式显式标记且不宣称全语义身份。此为接受条件加强，未新增源推理规则／公理，不由图合法推论 VC 已证或语义依赖完整；原生对应仍未由此闭合。


变宽字面量字节对应补充（2026-11-04）：edit 5 仍保留现有语义和所有前缀债务，不改变核心推理规则。LiteralEditBytes 新增 28 条闭合结论，描述规范十进制扫描、当前赋值解析、从旧私有字节按绝对偏移进行批量复制、前后缀字节和换行后位置保持，并接到实际源 CPS 的残余执行与旧 VC 不升级。同行后继移动、插入换行、前导零及误用新缓冲区偏移均有反例；它们解释编辑守卫的必要性。该字节模型使用实际 ASCII 及 LF 行列规则，不抽象为哈希相等。类型限值、printf／原 parser／环境绑定和 C 堆栈对应仍显式；有限真实原生字节重放不能代替所有原生实现对应或一般 AST 编辑正确性。


一般 simple AST 续算补充（2026-11-04）：edit 6 不增加新的源 CPS 推理规则，使用 ContinuationReuse 对任意实际 residual 的已有结论。原生从已比较的新私有源码重新调用现有 Bison grammar，保留实际前缀状态／fresh／VC，正常 lazy 类型与符号执行处理新语句；不由控制器导入 AST 或断言。独占行、未进入同级尾部及全部 clean-frontier 条件保持，宏历史／指令／注释／volatile 拒绝；更强背景语句投影须另行显式声明，不能冒充原 adapter 的字面量依赖接口。十进制字节模型不证明任意新 AST 的 parser／环境表示对应，所有旧 VC 和完整形式化信任边界仍保持。


edit 6 投影守卫修正（2026-11-04）：额外检查发现原新策略把声明合成的 initializer simple 节点按其共享源码区间投影，会同时遮住 int／char 声明差异。原 native clean-frontier 与 v1 字面量接口保持；新策略在 continuation 和 updater memo 两端排除任何与非 simple 普通节点重叠的区间。原候选、201／94／19 项通过范围和 native-prepass 反例均留档；新增类型／初始化区分回归，最终重跑不以旧通过掩盖新缺口。此修正不增加核心推理规则或公理。


多版本编辑切点补充（2026-11-04）：forkedit 7 将编辑解析与提交移到原生子进程，父 checkpoint 和旧版本保持；同一实际 cut 的未来编辑可只重新观察而不执行前缀。完整 packet 在拒绝前读完，子项独立保存 source／snapshot／edit history，旧版本观察不能充当新版本命中。EditedCheckpointFork 十四条闭合组合结论不增加核心推理规则或公理，仍要求真实当前 cut 的模型与全部旧 VC 有效；SourceExec 赋值／顺序／条件 residual 不冒充一般 C call／return。原生 COW／fd／parser／类型／状态对应及一般 CFG／pending 迁移仍未完成，测试不替代这些接口证明。


一般 callee 实现投影补充（2026-11-04）：新 opt-in 只转移历史 caller 观察，独立完整预解析当前源码，保留 body 外所有接口／类型／caller／输入，并以新的完整 contract-context adapter 声明授权省略背景。旧状态／VC／checker prompt 不重绑定，当前 body 和 transitive 证明债务全部刷新；新原生 cold 名称变化只在有限比较中用单射解释，实际旧 ledger 不改写。已有 ImplementationDependencies 仍要求真实 semantic context 对应和当前 callee contract 有效，字节投影／C scope／名称分配对应没有新公理化；pending／FrameRetention 仍走原拒绝。无新源推理规则，完整表示与质量／性能门槛继续未完。


函数体全局注解投影守卫（2026-11-04）：原 candidate 会把 body 内的 Import Coq 与实现一起省略，但原 ptrans 的命令处理实际修改 env.persist。真实 native prepass／缓存命中反例留档；新投影只可省略显式局部 Inv／Assert 注解，其他注解命令保留完整原背景并重执行，不能用 C 花括号假定 QCP command 局部化。ordinary comment／string 的命令字样先按字面量跳过。此为依赖接受条件加强，不新增源规则／公理；一般 native 作用域／投影对应仍未证明。


未进入 if 条件编辑补充（2026-11-04）：forkedit 9 只替换 clean AFTER cut 后首个同级未进入 if 的物理单行 header，body／CFG 拓扑及其余依赖严格保留，当前可达性重算。原生父项独立核对私有字节，子项调用原 Bison PP_IF parser；line remapping 不可作为物理字节坐标，所有原生编辑均拒绝。单独完整 condition adapter 声明、宏历史／volatile／pending 等守卫保持。观察前保存实际 WitnessInfo，防止 json_emitted 的临时视图丢失 raw manual VC；此冻结不运行 checker／updater。manual B 绑定冻结 manual／O identity，旧导出路径别名反例留档，当前 prompt／verdict 失效不绕过。无新源规则／公理，已有 SIf residual 与通用字节实例保留原模型前提，不冒充任意 C parser／call／COW refinement。


已完成查询中的错误路径 NL（2026-11-04）：旧 checkpoint-introduction 冷实验 row175／链表 point2／第三次 fragment+branches+paths 的 p4 原生 LOCAL／SEP 将 h2 绑定至 v_578_free，PROP 明确该值等于零。正确绑定请求及 computed POST 都含该事实，实际响应却断言此路径 h2 非空并已执行 ptail 更新，且错误句出现在完成目标的 p4 NL。p5 的非零事实不能作为 p4 前提；未发现请求重绑定或原生路径合并错误，也未由此宣称未证 VC 变成已证。该54/54、P95约104.162秒历史 arm 的质量 gate 因实际反例失败，原始计时／源码／回复不改写。BranchCurrentness 独立子项目九项闭合检查及 coqchk 建立可满足的 null-local slice、错误 NL／VC 矛盾及已有 call-frame／SourceExec false-branch 结论；英文解释和 native 名称／slot／void-call 对应分别人工审查，不冒充全部 C refinement。通用 adapter 提示新增当前路径 guard／nullness 对照与禁止从未选源码分支推导执行历史；这不是语义验证器、没有新的模型有效性证据，不增加源规则／公理。


无关字面量前缀复用补充（2026-11-04）：

独立 reuse-unexecuted-literals 在当前完整 native 预解析及全部输入捕获后，重建保守 CFG 的全 entry-to-target 切片；只可投影全部 required node 之外、独占物理行的 canonical 非负 int32 普通 name=integer 赋值。声明／类型／contract／Inv／调用／控制及其他字节严格，后方操作如经回边可到目标仍为依赖；不以源码先后或缓存的 control-slice JSON 代替重建。任一原生输入有 line remapping、main 有 splice／trigraph 均拒绝。混合继续须原完整 static-context-transition.v1 与 memo，实际事件／PRE／POST 严格绑定；gradual 无模型。

复用只运输原始历史观察，保留全部到达路径、未证 VC、原 checker prompt／ID／updater 记录，不恢复 native 状态、不向当前函数入口 key 发布投影观察。当前外层 source／snapshot／结构及证明待办更新；pending／effects／历史 FrameRetention 跨版本仍拒绝。IrrelevantLiteralReuse 在两程序图模拟和所有相关位置实际 semantic step 相同的前提下证明双向所有目标 trace 相同，故全状态／VC 观察也相同；显式后方回边反例排除行号直觉。native CFG／literal／绑定及 adapter 声明到这些语义前提的对应仍显式，测试不代证明。未增加核心推理规则或公理，也不据此宣称任意 CFG 编辑、pending 迁移或真实模型质量／P95 验收完成。


== Gradual 的全部 NL 服务隔离（2026-11-04）

原生 QCP_HYBRID_NL_UPDATE=gradual 原只跳过 updater，继承的 external／llm／codex NL checker 仍可运行。e4e 旧版在直接 native、整程序 launcher、函数 worker 三条路径各触发本地记录 checker 七次；真实模型调用为零，原始反例归档。现原生 HybridCheckerMode 在 gradual 下返回无 oracle，mock verdict 同样不生效；launcher 在最终有效 updater mode 为 gradual 时显式传播 checker off，既覆盖显式参数也覆盖继承模式。显式配置混合 adapter 仍选择 external 混合模式，step／trace 的 checker 行为保持。

此修正保持原生所有 safety／type／permission／entailment 和原始 VC；与显式 checker-off 的完整状态／VC 精确对照，未知 MemoryRead 义务仍 open，精确符号程序仍可由实际符号检查完成。并未通过关闭 VC 获得验证成功。NoUpdaterProjection 的空 NL／符号组件／ledger 保持及 empty updater soundness 既有结论不变，不新增源规则／公理；环境／native 表示对应仍显式。独立 gradual 文档说明原路径 imprecision、H／H?／pending、生命周期失效及与 pinned GVC0 的对应／差异；历史81例trace对照不冒充当前全量pass，离线VC也不冒充已执行的runtime checks。真实混合模型质量／性能门槛继续独立。
