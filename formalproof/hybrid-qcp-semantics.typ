
#set document(
  title: "Hybrid QCP: Formal Semantics",
  author: "Hybrid QCP",
  description: "混合规约验证器的形式化规范草案；对照 Gradual C0，采用 QCP 的分离逻辑表示。",
)
#set page(
  paper: "a4",
  margin: (x: 20mm, top: 20mm, bottom: 19mm),
  numbering: "1",
  header: context if counter(page).get().first() > 1 {
    align(right, text(size: 8pt, fill: rgb("64748b"))[Hybrid QCP · Draft 0.5])
  },
)
#set text(font: ("Noto Sans CJK SC", "DejaVu Sans"), size: 10pt, lang: "zh")
#set par(justify: false, leading: 0.6em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(size: 16pt, weight: "bold", fill: rgb("1f2937"))
#show heading.where(level: 2): set text(size: 11.5pt, weight: "bold")
#show math.equation: set text(font: "New Computer Modern Math")
#show raw: set text(font: ("DejaVu Sans Mono", "New Computer Modern Math", "Noto Sans CJK SC"), size: 8pt)
#set math.equation(numbering: none)
#let fn(name) = math.op(name)

#align(center)[
  #text(size: 23pt, weight: "bold")[Hybrid Verifier] #linebreak() #text(size: 9pt, fill: rgb("245ba7"))[修正规则已并入主体；实现差异与可信边界见末节。]
]
#v(5mm)

= 断言语言

$
phi ::= & fn("emp") | P | fn("data_at")(a,T,v)
  | fn("undef_data_at")(a,T) \
 & | p(overline(e)) | phi * phi | exists z.phi
  | phi or phi | (e ? phi : phi).
$
$
tilde(phi) ::= & phi | text(fill: std.rgb("245ba7"), fn("NL")(n) and phi)
  | tilde(phi) * tilde(phi) | exists z.tilde(phi) \
 & | tilde(phi) or tilde(phi)
  | (e ? tilde(phi) : tilde(phi)).
$


// R8：Fresh 是 Ensure 分支的二状态效果，不是普通纯谓词或所有权。
`Ensure` 的每个 DNF 分支另可带正向 `Fresh(a,n)` 效果，与该分支共享量词见证。其含义是 n>0、a≠0、该区域在调用前未分配而在调用后存活，并保持入口已有的分配域；内容及所有权由普通后置条件描述。不允许在 Require、Assert、Inv、否定或蕴含内部引入 Fresh。

// CPS definitions. Gray blocks and blue fragments use native Typst formatting.
// Each displayed code line has its own source line; no marker parser is used.
#let iff = math.arrow.l.r.double
#let source(body) = text(size: 8.5pt, fill: rgb("64748b"))[对照：#body]
#let ty(name) = text(size: 9pt, weight: "bold")[#name]

// #pagebreak()
= 程序状态

#grid(columns: (1.55fr, 1fr), column-gutter: 10pt, row-gutter: 8pt,
  [$e in "EXPR", s in "STMT"$], [程序表达式、语句],
  [$phi in "FORMULA", tilde(phi) in text(fill: std.rgb("245ba7"), "HFORMULA")$], [第一部分的形式／混合断言],
  [$r,t,overline("arg"),"bc" in "SVALUE"$], [接收者、值、实参、分支条件],
  [$delta in "SNAPSHOT"$], [原论文的堆内容快照],
  [$"id"(r;delta) in "SFIELD"$], [原论文的字段块],
  [$"id"(overline("arg");delta) in "SPREDICATE"$], [原论文的谓词块],
  [#text(fill: rgb("245ba7"))[$d in "RESOURCE"$]], [#text(fill: rgb("245ba7"))[QCP 空间资源，定义如下]],
  [$h_(?),h in text(fill: std.rgb("245ba7"), "HEAP" = "Bag"("RESOURCE"))$], [两个有限多重集],
  [$gamma in text(fill: std.rgb("245ba7"), Gamma = "VAR" arrow.r "ADDR")$], [#text(fill: rgb("245ba7"))[变量的存储地址；ADDR ⊆ SVALUE]],
  [$(id,"bc","pcs") in pi in Pi$], [路径条件栈],
  [#text(fill: rgb("245ba7"))[$"isHybrid" in {"true","false"}$]], [#text(fill: rgb("245ba7"))[路径的混合执行模式，独立于 NL 是否为空]],
  [#text(fill: rgb("245ba7"))[$eta in cal(P)("NLTEXT")$]], [#text(fill: rgb("245ba7"))[带逻辑绑定的 NL 描述]],
  [$tau : "occ"(h) arrow.r {"owned","seen"}$], [普通堆块的权限来源],
  [$nu in NN$], [新鲜符号下界],
  [#text(fill: rgb("245ba7"))[$cal(V) in cal(P)("HybridVC")$]], [#text(fill: rgb("245ba7"))[当前路径的混合 VC]]
)

$ text(fill: std.rgb("245ba7"), d ::= fn("data_at")(a,T,v) | fn("undef_data_at")(a,T) | p(overline(t))). $

$ sigma=("isHybrid",eta,h_(?),h,gamma,pi,tau,nu,cal(V)) in Sigma_H. $
$ overline(sigma)=sigma / cal(V), quad
[overline(sigma)_s tack.r exists overline(z).overline(sigma)_t] in "HybridVC". $

普通堆按分离合取解释，h? 中各块分别成立。τ 随 h 的块同步过滤／扩展，区分 owned／seen；新增只读观察标 seen，写入、移交和释放只能使用 owned。caller private 与 owned 分离，可以和 seen 重叠。fresh 从 ν 分配并推进 ν；所有路径保留已经生成的 VC。

== 优化扩展：独立 pending 与冻结恢复义务

pending 是独立的隔离队列，不属于 h、h? 或当前 NL 的前提。候选保存原事件的不可变 PRE、资源及逻辑绑定、H／H? 来源、路径与代码／状态版本；原生请求另绑定 analysis 与执行器版本。活跃状态的替换、展示字符串或新 NL 不能改写该原始证据。实际消费或覆盖的目标从候选中删除；无法描述的效果和生命周期变化仍按刷新边界或原屏障规则处理。

恢复需保留从原事件到恢复点的全部相关效果。`FrameRetention` 的前件固定为原 PRE，目标要求原资源的同一个权限见证在每项效果后仍保有权限且内存内容不变。H 来源还要求该见证与恢复点 h 的每项资源足迹分离；H? 来源只恢复为单独成立的观察事实，不要求与 h 分离，也不增加一份可分离所有权。updater 的 disjoint 仅提议生成此义务，不证明它；unknown、遗漏、失败或过期响应均不授权恢复。

`DelayedFrameRetention.v` 从既有 `HybridEffects.traced_frame` 证明该局部规则、效果串接及后续写入／消费反例，并证明恢复保持 NL 和既有 VC。其当前效果连接覆盖该 trace 模型中的写入与调用；尚未证明整个原生片段调度、free／realloc／地址重用及缓存实现的 refinement。逐步模式仍在单事件边界恢复；片段模式的受限跨事件接入见下节。不能以本局部定理宣称全部目标已完成。

写前读取绑定的形式化补充（2026-11-04）：`PreWriteReadPrefix.v` 将实际 `exec_assignment` 分解为 `addr_cps`、右值 `ceval` 与尚未执行的 `write_cps`。地址和值的读取可产生新 H? 和新符号，但具体 world 不变；在全部原读取及安全 VC 有效时，证明存在延伸旧绑定的 cut valuation，地址和值对应实际求值。`assignment_prefix_retention` 在该 cut 冻结原前件，并把保留义务加入原读取日志；后续执行必须保留这些义务。全效果恢复始终使用该 cut 绑定，受支持的资源／纯目标不能在之后任意重选变量值；后来写入同一实际地址仍阻断旧缓存恢复。

这些十二条闭合结论是 G4 写前快照接入所需的源 CPS 证明。后续原生接入在 singleton scalar assignment 的完整直线纯操作数读取后、WriteMem 之前捕获 cut；calls／strings／条件选择／volatile、record copy、复合赋值／incdec、多个 alternatives 与现有 pending／效果／barrier／片段仍保留原规则。先记录前缀自身 witness／safety 桥接义务，再冻结依赖和 native entry／cut／资源的实际 IDs 与 bindings，候选独立深拷贝，写入后销毁临时 scope。恢复仍重算全部效果和 scope／tier／版本守卫，不能借新 POST NL。完整原生地址／fresh／路径、solver 与效果 trace 到该模型的对应仍未由此证明，需继续补齐；不能把类型／语法守卫和 JSON 一致性称为该 refinement 的内核证明。

== 优化扩展：延后 NL 的符号片段

`fragment` 调度接纳右侧为已知有界纯整数加／减／乘的 int32 赋值。首写可使用有效入口 NL 及原混合桥接义务；后续事件只能访问明确 owned 的未取地址局部槽或由 owned 局部指针命名的单元／字段，且不能依赖 live H? 或 pending。C 语义仍按原顺序逐句执行。入口断言不可变保存；每次赋值后，live η 为空，待更新状态与入口历史另存，不能在中途推理时回填旧 η。片段最多八个事件，并限制状态／轨迹大小；边界以入口、全部有序事件及最终符号 POST 发起一次请求。

查询位置、调用／条件表达式、Assert／Inv、声明与作用域边界先刷新；不满足接纳条件的事件继续使用逐步规则。首写可将连带资源冻结于原有效 PRE 并隔离为 pending；后续 owned 写入累计效果，同足迹写入删除旧候选。候选版本／路径／绑定必须始终匹配原入口，不能在延后 NL 的中途新增 origin。读取需要 pending、未知符号算术或无法描述的效果先刷新；恢复仍产生由原 PRE 证明全效果不相交的 FrameRetention 义务，不以制造 unknown 或遗忘资源作为批处理条件。

`FragmentComposition.v` 直接复用 SourceExec.source_exec：内部写采用既有 empty_write_updater，末端更新由 update_fragment 在原入口与最终符号状态上建立 NL。source_fragment_sound 从源 CPS 执行成功及全部日志有效，推出实际 source_runs、最终 models、heap_wf、符号界及后续条件；fragment_exec_keeps_log 保留所有已有义务，fragment_update_preserves_components 保持 h、h?、γ、π、模式和 VC。fragment_updater_sound 只承担实际后世界中 NL 成立的外部数据接口前提，fragment_updater_scoped 约束逻辑绑定；它们不是对调度或程序安全的公理。另有旧入口 NL 不能冒充中间假设的反例结论。

`source_fragment_effects` 由实际 source_runs 构造完整写入轨迹，source_fragment_effects_frame 证明其 traced_frame。same_effects 以事件成员等价允许相同足迹去重，不能删去不同效果。source_fragment_boundary_retention_sound 将实际源片段、最终 NL oracle 与原入口冻结恢复 VC 组合，证明末端更新及 H／H? 来源保持；retention_boundary_ignores_end_nl 证明新 NL 不改变恢复义务。以上均无新增全局公理。

上述定理为片段组合及延迟恢复基础；C 接纳判定、事件／AST 对应、版本及生命周期证据仍须完整原生对应证明。当前有限接纳实现和少量对照不能代替 G3／G4 完整验收，亦不能宣称所有数据密集片段或性能目标已完成。

空作用域退出的原生 `fragment` 优化仍先刷新未完成片段，并执行原作用域清理。只有全部退出作用域均无 defined／given 绑定，清理前后 exist／given 列表完全相同且没有 fragment、pending、累计效果或 barrier 时，才以 `preserved-empty-scope` 原生事件保持当前 NL，零 updater 调用；实际变量退出继续原规则。`FragmentComposition.v` 从既有 LexicalStack 的空事件展开证明计算／state／log 不变、具体世界相同、任意当前 NL 保持，且不要求该空退出的 leave oracle 前提。多个空层级以空事件列表连接，不能依据末层为空忽略外层生命周期。原生 defined/given 记录及表示到该空事件模型的完整对应仍是接口；测试中的前后 printer 相同本身不充当证明。

== 原生地址别名修正：union 中的结构体字段

原生旧字段快捷规则将不同 field ID 直接当作分离，没有检查字段是否属于同一结构声明。例 `union U { struct A a; struct B b; }` 中，A.x 与 B.y 可以共享首地址；读取 a.x 后写 b.y 不得保留旧 a.x。这也适用于合法 common initial sequence，并非只由未定义的指针强转触发。

此前修复仅排除了可见 union 祖先／不同结构声明，并让原 PRE 已知字节重叠优先于 C0 字段身份捷径。后续字节范围补充进一步移除了该捷径：同一声明的不同字段、或基址不等，都不足以说明未知关系的完整字节区间不相交。现在统一使用编译器字节布局和明确分离义务；原冻结 PRE 反驳分离或恢复目标时仍禁止恢复。实际同基址的正常邻近字段、分离 owned frame 及明确区间／Fresh 依据继续保留，不能以无差别遗忘通过测试。

`DelayedFrameRetention.aliased_write_has_no_old_observation` 证明：若两个解释后的地址相同，且新旧值不同，写入后的世界不满足旧资源的观察。该结论没有新增公理，亦未证明原生地址标准化、编译器／ABI 布局和 typed logical slots 的一般对应。H／H?、同字段／异字段 union、明确 PRE 地址相等及两事件片段的原生回归保留于 `records/program-point-20261103/pending-layout-alias-20261103/`；全量审计以该目录的原始日志、哈希及 validation 为准。

== 优化扩展：程序点结果复用

`PointResultReuse.v` 为完整结果复用建立源 CPS 基础。source_cache_context 明确包含源码语句、符号输入、code 标识、fresh supply 及输入 VC log；source_cache_dependencies 对这些实际语义值逐项编码，匹配可推出完整 context 相等。source_cache_entry 保存既有 source_exec 计算及其结果，matching_source_cache_computes 推出同 context 的重放计算相同，source_cache_hit_sound 在原有 symcheck、谓词局部性及 NL updater 接口、模型／有界条件和全部最终日志有效的前提下复用 source_exec_sound。命中本身不产生任何新的 VC 有效性证明。

source_cache_keeps_incoming_vcs 保留旧义务；replay_does_not_validate_an_invalid_vc 证明无效义务仍阻断 log_valid；入口状态、fresh supply 或 proof ledger 改变均不能匹配。模型直接比较语义值，没有把文件哈希、配置字符串或 adapter 的声明当成语义等式公理。原生 frontend、JSON 序列化、摘要依赖完整性对应仍须补齐。

原生初期缓存完整程序点观察，命中时保留全部 alternatives、资源及未证 ledger；使用完整输入／失败查找／canonical 映射、执行器及协议源码、参数、环境与声明的 updater 依赖作版本守卫。外部 adapter 的完整语义依赖声明仍是显式可信接口；它不证明模型回复。缓存不升级证明状态，超时／失败不存成成功。该冻结版本尚未提供 continuation 续算、片段中途复用或局部修改后的选择性重算，不能据此宣称 G5／G8 已完成。

== 优化扩展：完整上下文的原生续算

部分 NL 断言的同 world frame（2026-11-04）：旧路径可能在调用 updater 前丢失仍有效的旧 NL。现对单一 NL-only partial checkpoint，在实际存在／Given ID、local 映射、pure 及 H／H? 资源多重集相同，且两侧无 pending／效果／barrier／片段／call context／FP spec 时，将原 NL 与声明目标合取；不经字符串或 solver 推断状态相同，不将 H? 升成 H。该最小 frame 修正在 step／point 中同样适用；fragment 另记录 preserved-same-world-nl-assertion 并省去冗余请求，gradual 仍遗忘 NL。完整 Assert 保持原替换规则，普通边界刷新和原 VC 不变。

NoUpdaterProjection 的 nl_assertion_step 将新目标 VC 绑定原 freeze(before)，续算接收 old eta ++ added。八条结论证明保留组件／旧事实、原 antecedent、以原 PRE 有效性为前提的当前模型、原／新 VC 保持和新假事实不可自证，不需要 write-updater oracle。原生绑定／比较到同 world 的表示对应仍未由此证明。旧 Assert 的保守目标×输入组合仍全部保留；裸 partial NL disjunction 的既有 cardinality 错误也仍显式失败，不能据此宣称一般 checkpoint、全路径效率或完整目标已经完成。

上述缓存快照之后，原生新增受控查询序列的 continuation。父进程在观察点暂停，保留 C 栈、完整 PSTree／环境、全部活跃状态槽、witness／VC、新鲜名及路径／候选证据；fork 的观察子进程通过原导出路径产生结果，父进程不由 JSON 重建状态。子进程可能继续解析翻译单元后缀，因此父进程在继续前恢复共享输入描述符的偏移。已剪去任何活跃 continuation 的查询不保留可续算快照；目标已有观察、依赖变化或配置／输入不匹配也重新执行。原调用、循环摘要和证明欠账仍保留。

`ContinuationReuse.v` 明确保存实际源残余语句、符号状态、fresh、VC log 和 continuation 函数。source_sequence_handoff 是 SourceExec 的真实 CPS 交接等式；匹配全部实际依赖才得到相同剩余计算。source_resume_sound 仍要求原 checker／NL oracle 接口、当前状态模型、有界与 scoped 条件及最终 VC 有效性。所有保存 alternatives 的原日志继续保留，续算不能证明无效旧 VC。残余程序安全与前后缀串接实例化已有 program_configuration，保留其中 todo／call 控制栈；反例说明旧目标剪枝会丢失新目标的到达，故不得续算该残缺队列。

续算私有协议现为 v2，每次重新绑定当前生成配置的路径；bridge 在启动 adapter 前核对规范化配置摘要，缓存另绑定该文件的实际字节。旧观察目录的配置不是新查询的活跃配置，执行中配置变化亦会丢弃状态。配置摘要仍不证明 NL oracle 的语义正确性。

显式 `--resume-literal-edits` 新增单 checkpoint 的 `edit 5` 扩展（兼容 `edit 4`）：完整当前语法预检后，仅允许当前普通语句 AFTER 后、尚未进入或翻译的同级直线尾部中，已在作用域内的 signed int32 变量之非负十进制赋值常量变化；变宽仅限独占物理行的赋值，行前后只可有空白，旧协议仍限等宽。原生逐项验证旧 raw AST、位置、类型、全部私有输入字节及查找映射，先准备整个 delta 与新目标，接纳后共同更新未来 raw 常量、私有源码字节长度与该语句两份终点列坐标；不改变换行或后续语句起点；正常惰性翻译与 C 符号执行随后执行新值。其他代码／契约／环境／输入必须匹配，volatile、跨声明或控制边界以及任一实际 pending／效果／barrier／fragment／历史 FrameRetention 元数据均拒绝。混合模式还要求投影 updater 接口及完整语义依赖声明；新事件与 PRE／POST 不抹去新值，旧前缀证据归档并保留版本，续算历史不发布为普通入口缓存结果。

`ContinuationReuse.v` 的 replace_source_suffix 保留真实 cut 的状态、fresh、ledger 与 return continuation，改用新残余语句及 code identity；证明实际执行新语句、旧 VC 不被删除或证明升级。edited_suffix_sound 要求 cut 在当前 predicate／NL 解释下仍有模型及最终 VC 有效；旧 pending 证书不能自动提供此前提。具体源程序串接仍要求该 cut 是当前前缀的真实运行结果。这六条局部结论不证明字节投影／lexer 位置／raw AST／原生状态或 OS 的 refinement，一般 AST 编辑、pending 迁移及 checkpoint 森林组合仍未实现。

`LiteralEditBytes.v` 在上述语义切点结论之下补充 ASCII 字节层规范：规范无前导零十进制 token 经过扫描得到实际数值；保持原赋值头及空白／分号可解析为当前局部赋值，继而接到真实 SourceExec 及旧 VC 保持。批量复制定理按旧绝对偏移从不可变原始字节构造全部新片段，覆盖前序变宽时后序索引的移动；前缀／后缀字节、换行后的行列保持及终点列差值均有一般结论，并给出同行后继、插入换行、前导零与旧偏移误用于新缓冲区的反例。限值为显式类型参数；原生 signed int32 上限、printf、旧 header 到原生变量／类型绑定、C parser／内存／栈实现仍为对应接口，不由这些定理自动认证。原生接受记录的精确字节与数值另作有限 Coq 重放；不把样例重放说成全体 C 实现 refinement。

显式 `--resume-statement-edits` 的原生 edit 6 将上述切点复用扩展到未来同级直线尾部、独占物理行的普通 simple AST：完整当前语法预检后，原生独立核对旧未进入／未翻译节点及全部私有输入，从新快照按核验范围读取真实字节，再调用既有增量 Bison grammar 的独立 scanner，必须恰好得到一个同起点范围的 PP_SIMPLE。声明与 synthesized initializer simple 节点可能共用同一源码区间，故 continuation／memo 两端均排除与非 simple 普通节点重叠的投影，防止类型／声明／初始化字节被隐藏；全部 AST／源码先准备，目标验证后共同提交；变量、算术／条件 RHS、复合赋值、自增以及正常 executor 支持的调用／内存效果继续走原惰性绑定／类型与符号执行。macro 历史即使已 undef 仍拒绝，预处理指令／注释／volatile 新片段拒绝；旧 pending／效果／fragment／FrameRetention 元数据仍不可跨版本。混合模式须显式声明更强的 static-context-statement-transition.v1，不能以旧字面量投影声明替代。ContinuationReuse 的任意 residual 结论仍以实际当前语句及 cut 模型为前提；LiteralEditBytes 的十进制子集证明不冒充任意 AST parser refinement。C parser／绑定／类型／堆栈对应、CFG 编辑、插入删除、前缀 checkpoint 选择和 pending 迁移仍未完成。

当前原生接口只在一个控制器所有的有界序列内保留一个活跃 checkpoint，结束／超时／错误会关闭它；不是磁盘 continuation 格式或后台 daemon。缓存／adapter／输入版本在每次查询重新核对。续算结果目前不写到普通函数入口结果缓存键，因为其中尚未绑定先前查询刷新和 oracle 历史；不能假装其入口与普通冷查相同。原生 COW、fd／环境、候选／solver 表示及全部 PSTree 槽与这些语义值的整体对应仍未证明，局部重算、片段结果复用及分支调度仍未完成。

== 优化扩展：调用方计算与实现证明依赖

`ImplementationDependencies.v` 的 caller_context 保存实际 ProgramExec 程序、完整契约表、符号输入、code、fresh 与 VC log；同一语义 context 的缓存观察仍等于 exec_program 的计算。外部函数实现不是契约驱动计算的直接输入，但 reused_caller_sound_for_current_implementations 仍要求*当前*实现满足 program_interfaces，其中包括当前 declared_contract 和调用 updater 的语义接口；原日志有效性亦须独立提供。旧实现的正确性不能替代这些前提。reused_caller_keeps_vcs 保留输入义务，body_refresh_cannot_validate_invalid_caller_vc 排除借刷新证明无效义务。

版本工作表遍历程序的所有 callee，包括两侧分支。每一相关实现始终保留当前版本的 pending 任务；body、契约 context 或 receipt 变化进入 invalidated 集合；未变版本没有新增 invalidation，但仍是未证任务。两个集合都不能产生 proof_valid。constant_implementation_contract 与 changed_body_can_violate_same_declared_contract 给出实际反例：保持原“返回零”契约，将实现改为返回一便不再满足该契约，即使调用方的契约驱动计算完全相同。

原生控制器通过显式 implementation registry 独立更新外部实现与回执版本，结果／续算仍保留 caller 状态、原 VC 与结构欠账，proof_valid 始终为 false。证明任务另绑定 caller 实际输入快照，防止契约变化复用旧证明 context。记录未变化版本只是避免重复失效通知，不是接受证明。解析／updater／显式语义依赖也读取的文件继续严格触发状态失效；证明刷新后再次检查语义输入。快照读取失败保留显式未决欠账，deadline 失败不能缓存为成功。

此扩展只支持独立翻译单元之间的条件状态复用；同源文件仍按整翻译单元失效，片段计算缓存和函数内部的选择性重算尚未接入。registry 是显式依赖声明，尚未证明自动链接、传递依赖发现、原生摘要到实际语义 context 的完整对应；回执内容亦未经契约证明检查。上述局部结论不补足这些边界。

== 优化扩展：不可变 checkpoint 与片段结果缓存

`--continuation-cache-size` 可在受控序列内保留有界的完整原生 checkpoint；入口通过 fork 派生出口，原入口的解释器／PSTree、全部状态槽、solver、fresh、witness 与 pending 冻结证据不被子计算改写。每个缓存项保存观察及可选的活跃原生出口。已剪枝的观察可重放，但不能冒充完整可续算状态。缓存命中验证实际复制的观察字节，拒绝改变的 journal／结果与非普通文件；刷新／失败不升级 VC。

片段键包含实际入口 checkpoint 与完整语义配置／输入版本以及目标。序列中的 from_query 明确引用一个较早查询的入口；只有同一入口的同一目标才能复用原片段结果。不同入口的 NL／状态／fresh／VC 历史不能仅因目标相同而混用。当前 checkpoint 上再次观察另计 checkpoint_observation，不称为不同入口的片段命中。命中时不运行该区间的符号执行或 updater，仍可从保存的真实出口派生后续查询；不从 JSON 恢复原生断言。若依赖变化或没有可用入口，则重新从函数入口执行，并明确报告 cold。

私有 fork 3 扩展保留 snapshot 2／next 2 兼容路径。Linux 控制器临时作为 child subreaper，经短期 launcher 采用 COW worker，使祖先 checkpoint 可独立淘汰与回收，不需要保留整条祖先进程链。控制连接验证 peer UID、所属环境标记和已采用的 PID，在发送 attached ACK 前取得 pidfd；未所属进程不能变成缓存 worker。子进程重新绑定自己的输出流／journal 和当前生成配置，保留事件序号；源 checkpoint 在每次派生前恢复捕获的输入 fd 偏移。结束／超时／原生崩溃清理所有所属 native、adapter 及 model 子进程并回收采用的孤儿，随后恢复原 subreaper 设置。

`CheckpointCache.v` 将片段 memo 连接实际 resume_source／SourceExec 计算及真实源序列交接，要求完整语义请求匹配；不同状态、fresh 或 VC log 拒绝匹配。持久 store 的子项发布不改写父项；祖先淘汰不改变完整保存的子 continuation。全部 alternatives 的 Forall2 对应仍保留每一项计算和 VC；缓存不能证明无效 VC。原 checker、NL oracle、模型／有界条件和最终日志有效性仍是安全前提。这些结论没有把 PID、UUID 或文件摘要当成语义等式公理，也不证明 COW／fd／solver／PSTree／候选表示的整个 refinement；前端覆盖性与该表示对应仍是未完边界。

当前缓存保留在一个控制器所有的有界序列内，源文件仍按整个翻译单元匹配。跨进程持久化及同源局部修改后的选择性重算尚未完成；不能因片段区间命中就宣称 G5／G8 完成。

// $ "RESULT"={"success"(),"failure"()}, $

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("pc-add(π, t)        : Π → SVALUE → Π") #linebreak()
  #raw("pc-push(π, id, bc)  : Π → ID → SVALUE → Π") #linebreak()
  #raw("pc-all(π)          : Π → P(SVALUE)") #linebreak()
  #raw("check(π,t)         : Π → SVALUE → {true, false}") #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("havoc(σ,X)         // 仅 fresh 化 X 内的 owned 存储；保持 seen")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addcheck(σ,location,G) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  v := (location, σ/𝒱 ⊢ G)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  ")$cal(V)_f$#raw(" := ")$cal(V)_f$#raw(" ∪ {v}")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  return σ.𝒱 ∪ {v}")] #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("update(source_code,σ₁,s,σ₂) =")] #text(fill: rgb("245ba7"))[#raw("σ₂[η := LLM(source_code,σ₁,s,σ₂)]")]
]


#pagebreak()
= eval：表达式求值

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("eval(σ,e,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → EXPR → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → SVALUE → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("eval(σ, t, Q) = Q(σ, t)") #linebreak()
  #raw("eval(σ, x, Q) = ")#text(fill: rgb("245ba7"))[#raw("read(σ, σ.γ(x), T, Q)  \\\\QCP store local variables in heap")] #linebreak()
  #h(0pt) #linebreak()
  #raw("eval(σ₁, op(es), Q) =") #linebreak()
  #raw("  eval(σ₁, es, λσ₂,ts.") #linebreak()
  #raw("    Q(σ₂,op′(ts)))") #linebreak()
  #h(0pt) #linebreak()
  #raw("eval(σ₁, e.f, Q) =") #linebreak()
  #raw("  eval(σ₁, e, λσ₂,t.") #linebreak()
  #raw("    if (∃ ")#text(fill: rgb("245ba7"))[#raw("data_at(field(r,f),")$T_f$#raw(",δ)")]#raw(" ∈ σ₂.h .")
  #raw(" check(σ₂.π, r = t)) then") #linebreak()
  #raw("      Q(σ₂, δ)") #linebreak()
  #raw("    else if (∃ ")#text(fill: rgb("245ba7"))[#raw("data_at(field(r,f),")$T_f$#raw(",δ)")]#raw(" ∈ σ₂.h? .")
  #raw(" check(σ₂.π, r = t)) then") #linebreak()
  #raw("      Q(σ₂, δ)") #linebreak()
  #raw("    else if (")#text(fill: rgb("245ba7"))[#raw("σ₂.isHybrid")]#raw(") then") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₂,e.f,∃v. data_at(field(t,f),")$T_f$#raw(",v))")] #linebreak()
  #raw("      δ := fresh") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("      Q(σ₂{")] #linebreak()
  #raw("        h? := σ₂.h? ∪ {")#text(fill: rgb("245ba7"))[#raw("data_at(field(t,f),")$T_f$#raw(",δ)")]#raw("},") #linebreak()
  #raw("        π := pc-add(σ₂.π, {t ≠ null}),") #linebreak()
  #raw("        ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw("}, δ)") #linebreak()
  #raw("    else failure())") #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,*e,Q) = eval(σ,e, λu,a. read(u,a,T,Q))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,e₁ && e₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ,e₁, λu,b. branch(u,e₁,b,")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. eval(v,e₂, λw,c. Q(w,if c then 1 else 0)),")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. Q(v,0)))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,e₁ || e₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ,e₁, λu,b. branch(u,e₁,b,")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. Q(v,1),")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. eval(v,e₂, λw,c. Q(w,if c then 1 else 0))))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,e₀ ? e₁ : e₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ,e₀, λu,b.")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    branch(u,e₀,b,λv. eval(v,e₁,Q),λv. eval(v,e₂,Q)))")] #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("read(σ,a,T,Q):")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if data_at(a′,T,v) ∈ σ.h  and check(σ.π,a=a′): return Q(σ,v)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if data_at(a′,T,v) ∈ σ.h? and check(σ.π,a=a′): return Q(σ,v)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if ¬σ.isHybrid: return failure()")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  v := fresh")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  𝒱′ := addcheck(σ,a,∃z. data_at(a,T,z))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  return Q(σ[h? += data_at(a,T,v),")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("             π := pc-add(σ.π,{a ≠ null}), 𝒱 := 𝒱′],v)")] #linebreak()
]

eval-p 不增加运行时检查；eval-c 不扩展 h?／π。读取产生的新增观察标 seen，不授予写入或释放权限。

#pagebreak()
= produce：加入断言

// R4：结构规则只处理准备结果；同一源实例共享读取、量词和匹配见证。
源断言经 `prepare(σ,φ̃)` 得到携带读取轨迹及资源来源的闭合分支：同一源实例固定其编译上下文，共享全部参数、重复读取和量词／NL 绑定；后续只作实参代入与 fresh 重命名，不按新缓存重算 Δh。避免变量捕获，短路仅准备选中分支。下列结构规则记为 produce₀／consume₀；源入口沿用 Coq 的源准备、produce_observed_source／consume_certified_tagged_source 接口。

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("produce₀(σ,φ̃,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("HFORMULA")]#raw(" → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("produce₀(σ,emp,Q) = Q(σ)") #linebreak()
  #raw("produce₀(σ,P,Q) =") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  P′ := P   // 已准备，无隐式读取")] #linebreak()
  #raw("  Q(σ[")#text(fill: rgb("245ba7"))[#raw("")]#raw("π := pc-add(σ.π,")#text(fill: rgb("245ba7"))[#raw("P′")]#raw(")])") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce₀(σ,data_at(a,T,v),Q) = Q(σ[h ⊎= data_at(a,T,v),τ := extend-origin(τ)])")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce₀(σ,undef_data_at(a,T),Q) = Q(σ[h ⊎= undef_data_at(a,T),τ := extend-origin(τ)])")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce₀(σ,p(ts),Q) = Q(σ[h ⊎= p(ts),τ := extend-origin(τ)])")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce₀(σ,NL(n) ∧ φ,Q) = produce₀(σ[isHybrid := true,η := join(σ.η,n)],φ,Q)")] #linebreak()
  #raw("produce₀(σ₁,φ̃₁ * φ̃₂,Q) =")
  #raw(" produce₀(σ₁,φ̃₁,λσ₂. produce₀(σ₂,φ̃₂,Q))") #linebreak()
  // #raw("produce₀(σ₁,φ̃₁ ∧ φ̃₂,Q) =")
  // #raw(" produce₀(σ₁,φ̃₁,λσ₂. produce₀(σ₂,φ̃₂,Q))") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce₀(σ,∃z.φ̃,Q) = produce₀(σ,φ̃[z:=α],Q)   where α = fresh")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce₀(σ,φ̃₁ ∨ φ̃₂,Q) =")]
  #text(fill: rgb("245ba7"))[#raw(" produce₀(σ,φ̃₁,Q) ∧ produce₀(σ,φ̃₂,Q)")] #linebreak()
  #raw("produce₀(σ₁,e ? φ̃₁ : φ̃₂,Q) =") #linebreak()
  #raw("  eval-p(σ₁,e,λσ₂,t.") #linebreak()
  #raw("    branch(σ₂,e,t,") #linebreak()
  #raw("      λσ₃. produce₀(σ₃,φ̃₁,Q),") #linebreak()
  #raw("      λσ₃. produce₀(σ₃,φ̃₂,Q)))")
]

// extend-origin 复用该准备实例的逻辑资源／只读观察分区；不把整个输出堆改标 owned。
`produce(σ,φ̃,Q)` 对 prepare 的各闭合分支执行 produce₀，保留原上下文及其 τ；新增逻辑资源标 owned，仅由隐式读增加的权限标 seen。参数代入与存在绑定作用于整份资源／NL 公式。

= branch：分支与失败恢复

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("branch(σ,e,t,")$Q_T$#raw(",")$Q_F$#raw("):") #linebreak()
  #raw("  ")$pi_T$#raw(" := pc-push(σ.π,fresh,t)") #linebreak()
  #raw("  ")$pi_F$#raw(" := pc-push(σ.π,fresh,¬t)") #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[$sigma_T$#raw(" := σ[π := ")$pi_T$#raw("]")] #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[$sigma_F$#raw(" := σ[π := ")$pi_F$#raw("]")] #linebreak()
  #h(0pt) #linebreak()
  #raw("  if (")#text(fill: rgb("245ba7"))[#raw("σ.isHybrid")]#raw(") then") #linebreak()
  #raw("    ")$"res"_T$#raw(" := if ¬check(σ.π,¬t) then ")$Q_T$#raw("(")#text(fill: rgb("245ba7"))[$sigma_T$]#raw(") else failure()") #linebreak()
  #raw("    ")$"res"_F$#raw(" := if ¬check(σ.π,t)  then ")$Q_F$#raw("(")#text(fill: rgb("245ba7"))[$sigma_F$]#raw(") else failure()") #linebreak()
  #raw("    if ((")$"res"_T$#raw(" ∧ ¬")$"res"_F$#raw(") ∨ (¬")$"res"_T$#raw(" ∧ ")$"res"_F$#raw(")) then") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ,e,if ")$"res"_T$#raw(" then t else ¬t)")] #linebreak()
  #raw("    return ")$"res"_T$#raw(" ∨ ")$"res"_F$ #linebreak()
  #raw("  else") #linebreak()
  #raw("    return") #linebreak()
  #raw("      (if ¬check(σ.π,¬t) then ")$Q_T$#raw("(")#text(fill: rgb("245ba7"))[$sigma_T$]#raw(") else success()) ∧") #linebreak()
  #raw("      (if ¬check(σ.π,t)  then ")$Q_F$#raw("(")#text(fill: rgb("245ba7"))[$sigma_F$]#raw(") else success())")
]

#pagebreak()
= consume：外层接口

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume(σ,φ̃,Q) =") #linebreak()
  #raw("  F := prepare(σ,φ̃)") #linebreak()
  #raw("  σ₁ := σ[𝒱 := addcheck(σ,loc(φ̃),source-goal(F))]") #linebreak()
  #raw("  σ₂ := consolidate(σ₁)") #linebreak()
  #raw("  plan := QCP-match(copy(σ₂),F)  // 整份分支选择和共享见证") #linebreak()
  #raw("  σ₃ := σ₂[𝒱 := addcheck(σ₂,loc(φ̃),whole-formula(plan))]") #linebreak()
  #raw("  consume₀(σ₃,σ₃.isHybrid,σ₃.h?,σ₃.h,erase-NL(plan),") #linebreak()
  #raw("    λu,h?′,h′. finish-consume(σ₂,plan,u,h?′,h′,Q))") #linebreak()
  #raw("") #linebreak()
  #raw("finish-consume(original,plan,u,h?′,h′,Q) =") #linebreak()
  #raw("  retained := retained-tags(original.τ,plan)") #linebreak()
  #raw("  u′ := restore-same-footprint(u,h?′,h′,retained)") #linebreak()
  #raw("  Q(u′)  // 同一逻辑移交见证；NL 分支清缓存，只保留认证的局部框架")
]

// R2/R3：source-goal 使用实际完整源编译；整方案 VC 不假定匹配器正确。
`source-goal(F)` 是 prepare 所得闭合公式的完整目标；`whole-formula(plan)` 保留同一方案中的全部分离结构与 NL。finish-consume 复用 CertifiedTaggedSourceConsume／TaggedSourceContinuation 中认证的同一次准备、消费和 retained 资源见证；不精确资源不得凭另一份见证恢复框架。

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("consolidate(σ) = σ[π := pc-add(σ.π,sep-facts(σ.h))]")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("sep-facts({c₁,…,cₙ}) = {addr(cᵢ) ≠ addr(cⱼ) | i < j, cᵢ,cⱼ ∈ STORAGE}")]
]

#text(fill: rgb("245ba7"))[These facts follow from the separating interpretation of ordinary storage chunks. They assert no separation within h? or between h? and h.]

QCP-match 表示底层的试匹配。


#text(fill: rgb("245ba7"))[L 是地址未向程序暴露的活跃局部变量。h ↾ γ(L) 只保留这些变量自身的存储块，不保留其指向的对象；这是 QCP 栈存储相对于原文清空整个堆的适配。]

== consume₀：求值、递归与局部检查

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume₀(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("{true,false}")]#raw(" → HEAP → HEAP → FORMULA →") #linebreak()
  #raw("  (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → HEAP → HEAP → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("consume₀(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("emp")]#raw(",Q) = Q(σ,h?,h)") #linebreak()
  #raw("consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,P,Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],P,λσ₂,t.") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(P),t)")] #linebreak()
  #raw("    Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("π := pc-add(σ₃.π,{t}), 𝒱 := 𝒱′")]#raw(" ],h?,h))") #linebreak()
  #raw("consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₁ * φ₂,Q) =") #linebreak()
  #raw("  consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₁,λσ₂,h?′,h′. consume₀(σ₂,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?′,h′,φ₂,Q))") #linebreak()
  #raw("consume₀(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("∃z.φ")]#raw(",Q) = consume₀(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("φ[z:=w")]#raw("],Q)") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  // w is the shared witness returned by QCP matching/unification.")] #linebreak()
  #raw("consume₀(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("φ₁ ∨ φ₂")]#raw(",Q) = consume₀(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("φᵢ")]#raw(",Q)") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  // i and its instantiation come from QCP matching; retain residual VCs.")] #linebreak()
  #h(0pt) #linebreak()
  #raw("consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,e ? φ₁ : φ₂,Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],e,λσ₂,t.") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    branch(σ₃,e,t,") #linebreak()
  #raw("      λσ₄. consume₀(σ₄,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₁,Q),") #linebreak()
  #raw("      λσ₄. consume₀(σ₄,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₂,Q)))") #linebreak()
]


#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,p(")$overline(e)$#raw("),Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],")$overline(e)$#raw(",λσ₂,")$overline(t)$#raw(".") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    (h′,b₁) := heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h,σ₃.π,p(")$overline(t)$#raw("))") #linebreak()
  #raw("    if ")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(" then") #linebreak()
  #raw("      (h?′,b₂) := heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h?,σ₃.π,p(")$overline(t)$#raw("))") #linebreak()
  #raw("      if ¬b₁ ∧ ¬b₂ then ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(p(")$overline(e)$#raw(")),p(")$overline(t)$#raw("))")] #linebreak()
  #raw("      else ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := σ₃.𝒱")] #linebreak()
  #raw("      Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw(" ],h?′,h′)") #linebreak()
  #raw("    else if b₁ then Q(σ₃,h?,h′)") #linebreak()
  #raw("    else failure())") #linebreak()
  #h(0pt) #linebreak()
]

#pagebreak()
#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("data_at(")$e_a$#raw(",T,")$e_v$#raw(")")]#raw(",Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],(")$e_a$#raw(",")$e_v$#raw("),λσ₂,(a,v).") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    (h′,b₁) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,v)")]#raw(")") #linebreak()
  #raw("    if ")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(" then") #linebreak()
  #raw("      (h?′,b₂) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h?,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,v)")]#raw(")") #linebreak()
  #raw("      if ¬b₁ ∧ ¬b₂ then ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(data_at(")$e_a$#raw(",T,")$e_v$#raw(")),data_at(a,T,v))")] #linebreak()
  #raw("      else ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := σ₃.𝒱")] #linebreak()
  #raw("      Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw(" ],h?′,h′)") #linebreak()
  #raw("    else if b₁ then Q(σ₃,h?,h′)") #linebreak()
  #raw("    else failure())") #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume₀(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(")$e_a$#raw(",T)")]#raw(",Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],")$e_a$#raw(",λσ₂,a.") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    (h′,b₁) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(")") #linebreak()
  #raw("    if ")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(" then") #linebreak()
  #raw("      (h?′,b₂) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h?,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(")") #linebreak()
  #raw("      if ¬b₁ ∧ ¬b₂ then ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(undef_data_at(")$e_a$#raw(",T)),undef_data_at(a,T))")] #linebreak()
  #raw("      else ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := σ₃.𝒱")] #linebreak()
  #raw("      Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw(" ],h?′,h′)") #linebreak()
  #raw("    else if b₁ then Q(σ₃,h?,h′)") #linebreak()
  #raw("    else failure())") #linebreak()
]

== heap-rem-pred 与 heap-rem-acc

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,p(")$overline(t)$#raw(")) : ")#text(fill: rgb("245ba7"))[#raw("{true,false}")]#raw(" → HEAP → Π → ")#text(fill: rgb("245ba7"))[#raw("PREDICATE")]#raw(" →") #linebreak()
  #raw("  HEAP × {true,false}") #linebreak()
  #raw("heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,d) : ")#text(fill: rgb("245ba7"))[#raw("{true,false}")]#raw(" → HEAP → Π → ")#text(fill: rgb("245ba7"))[#raw("STORAGE")]#raw(" →") #linebreak()
  #raw("  HEAP × {true,false}") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("PREDICATE = {p(")$overline(t)$#raw(") | p is a declared predicate}")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("STORAGE = {data_at(a,T,v), undef_data_at(a,T)}")] #linebreak()
  #h(0pt) #linebreak()
  #raw("heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,p(")$overline(t)$#raw(")) =") #linebreak()
  #raw("  if ∃p(")$overline(r)$#raw(") ∈ K. check(π,")$and.big_i t_i = r_i$#raw(") then") #linebreak()
  #raw("    if ¬isHybrid ∨ precise-certified(p,ts) then (K ∖ {p(")$overline(r)$#raw(")},true)") #linebreak()
  #raw("    else (∅,true)") #linebreak()
  #raw("  else (∅,false)") #linebreak()
]

// R2：无认证时保守遗忘，外层仅凭同足迹证书恢复 retained。
precision 指同一内存中的 footprint 唯一；混合消费未获认证时保守遗忘，外层仅凭同足迹证书恢复 retained。

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,v)")]#raw(") =") #linebreak()
  #raw("  K′ := {c ∈ K | c ∈ ")#text(fill: rgb("245ba7"))[#raw("PREDICATE")]#raw("} ∪") #linebreak()
  #raw("        {c ∈ K | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw(" ∧") #linebreak()
  #raw("          (if ")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(" then ")#text(fill: rgb("245ba7"))[#raw("check(π,addr(c)≠a)")]#raw(" else ")#text(fill: rgb("245ba7"))[#raw("¬check(π,addr(c)=a)")]#raw(")}") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if ¬isHybrid: K′ := {c ∈ K′ | ¬storage-match(π,data_at(a,T,v),c)}")] #linebreak()
  #raw("  if ∃")#text(fill: rgb("245ba7"))[#raw("data_at(b,T,w)")]#raw(" ∈ K. check(π,")#text(fill: rgb("245ba7"))[#raw("a=b ∧ v=w")]#raw(") then (K′,true)") #linebreak()
  #raw("  else ({c ∈ K′ | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw("},false)") #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(") =") #linebreak()
  #raw("  K′ := {c ∈ K | c ∈ ")#text(fill: rgb("245ba7"))[#raw("PREDICATE")]#raw("} ∪") #linebreak()
  #raw("        {c ∈ K | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw(" ∧") #linebreak()
  #raw("          (if ")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(" then ")#text(fill: rgb("245ba7"))[#raw("check(π,addr(c)≠a)")]#raw(" else ")#text(fill: rgb("245ba7"))[#raw("¬check(π,addr(c)=a)")]#raw(")}") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if ¬isHybrid: K′ := {c ∈ K′ | ¬storage-match(π,undef_data_at(a,T),c)}")] #linebreak()
  #raw("  if (∃")#text(fill: rgb("245ba7"))[#raw("data_at(b,T,w)")]#raw(" ∈ K. check(π,a=b)) ∨") #linebreak()
  #raw("     (∃")#text(fill: rgb("245ba7"))[#raw("undef_data_at(b,T)")]#raw(" ∈ K. check(π,a=b)) then (K′,true)") #linebreak()
  #raw("  else ({c ∈ K′ | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw("},false)") #linebreak()
]

#text(fill: rgb("245ba7"))[R1 修正：`storage-match(π,d,c)` 仅对同类型存储块返回 true：data_at 目标要求 c 已初始化且通过上方地址与值相等的查询；undef_data_at 目标允许 c 已／未初始化，仅检查地址相等。其余情况返回 false。精确模式显式删除所有通过该匹配的块，不依赖另一条查询；混合模式保留原有不相交筛选。]

#pagebreak()
= exec：C 语句与 QCP 注释

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ,s,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → STMT → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("exec(σ,;,Q) = Q(σ)") #linebreak()
  #raw("exec(σ₁,s₁; s₂,Q) = exec(σ₁,s₁,λσ₂. exec(σ₂,s₂,Q))") #linebreak()
  #raw("exec(σ₁,if (e) {s₁} else {s₂},Q) =") #linebreak()
  #raw("  ")#raw("eval")#raw("(σ₁,e,λσ₂,t.") #linebreak()
  #raw("    branch(σ₂,e,t,λσ₃. exec(σ₃,{s₁},Q),λσ₃. exec(σ₃,{s₂},Q)))") #linebreak()
]

== 左值与写入

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("addr(σ,ℓ,Q) : ")$Sigma_H$#raw(" → LVALUE → (")$Sigma_H$#raw(" → ADDR → RESULT) → RESULT")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ,x,Q) = Q(σ,σ.γ(x))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ,*e,Q) = eval(σ,e,Q)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ₁,e->f,Q) = eval(σ₁,e,λσ₂,a. Q(σ₂,field(a,f)))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ₁,ℓ.f,Q) = addr(σ₁,ℓ,λσ₂,a. Q(σ₂,field(a,f)))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ₁,e₁[e₂],Q) = eval(σ₁,e₁,λσ₂,a.")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ₂,e₂,λσ₃,i. Q(σ₃,index(a,i,T))))")] #linebreak()
  #h(0pt) #linebreak()
  #raw("exec(σ₁,")#text(fill: rgb("245ba7"))[#raw("ℓ = e;")]#raw(",Q) =") #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[#raw("addr")]#raw("(σ₁,ℓ,λσ₂,a. eval(σ₂,e,λσ₃,t.") #linebreak()
  #raw("    consume-owned(σ₃,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(",λσ₄.") #linebreak()
  #raw("      produce(σ₄,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,t)")]#raw(",λσ₅.") #linebreak()
  #raw("        ")#text(fill: rgb("245ba7"))[#raw("Q")#raw("(update(source_code,σ₁,ℓ = e;,σ₅))")]#raw("))))") #linebreak()
]

== 声明与词法作用域

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,T x;,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  a := fresh stack address of type T; tag := owned")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  σ₂ := σ₁[γ(x) := a,h := σ₁.h ⊎ {undef_data_at(a,T)}] ")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  ")#raw("Q")#raw("(update(source_code,σ₁,T x;,σ₂))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,T x = e;,Q) = exec(σ₁,T x;,λσ₂. exec(σ₂,x = e;,Q))")] #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,{s},Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  B := the lexical scope of this block")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  exec(σ₁,s,λσ₂. Q(leave(B,σ₂)))")] #linebreak()

]

#text(fill: rgb("245ba7"))[consume-owned／leave 使用同一 owned 单元；实际写入或释放后过滤失效别名缓存。leave 恢复外层绑定并更新 η；未初始化声明产生 undef_data_at。]

#pagebreak()
== 函数调用与资源改写

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ₁,x = f(es);,Q) =") #linebreak()
  #raw("  require declared(f) ∧ arity(f)=length(es)") #linebreak()
  #raw("  eval(σ₁,es,λσ₂,ts.") #linebreak()
  #raw("    (pre,post) := instantiate(Require(f),Ensure(f),ts,σ₂)") #linebreak()
  #raw("    σ₂.𝒱 += addcheck(σ₂,loc(f),supported-exit-goal(pre))") #linebreak()
  #raw("    r := fresh(return_type(f)); post := post[__return:=r]") #linebreak()
  #raw("    retained := retained-tags(σ₂.τ,select(σ₂,pre))") #linebreak()
  #raw("    allocation(f) := lower-Fresh(Ensure(f))") #linebreak()
  #raw("    facts := guarded-alloc-facts(allocation(f),σ₂,r)") #linebreak()
  #raw("    if allocation(f) ≠ none:") #linebreak()
  #raw("      if foreign-primitive(f):") #linebreak()
  #raw("        σ₂.𝒱 += addcheck(σ₂,loc(f),live-regions-goal(extra-regions(f,σ₂)))") #linebreak()
  #raw("      else:") #linebreak()
  #raw("        σ₂.𝒱 += addcheck(σ₂,loc(f),post-facts-goal(σ₂,retained,post,facts))") #linebreak()
  #raw("    consume(σ₂,pre,λσ₃.") #linebreak()
  #raw("      σ₃.η := ∅") #linebreak()
  #raw("      σ₃.𝒱 += addcheck(σ₂,loc(f),call-frame-goal(σ₂,retained,pre))") #linebreak()
  #raw("      σ₃.π := pc-add(σ₃.π,facts)") #linebreak()
  #raw("      produce(σ₃,post,λσ₄.") #linebreak()
  #raw("        consume-owned(σ₄,undef_data_at(σ₄.γ(x),Tₓ),λσ₅.") #linebreak()
  #raw("          produce(σ₅,data_at(σ₅.γ(x),Tₓ,r),λσ₆.") #linebreak()
  #raw("            Q(update(source_code,σ₁,x=f(es);,σ₆)))))))") #linebreak()
  #raw("") #linebreak()
  #raw("guarded-alloc-facts(none,σ,r) = ∅") #linebreak()
  #raw("guarded-alloc-facts(some(n),σ,r) = {r=null ∨ P | P∈({r ≠ null} ∪") #linebreak()
  #raw("  {a=null ∨ r+n≤a ∨ a+k≤r | (a,k)∈regions(f,σ), k≠unknown}") #linebreak()
  #raw("  ∪ {r≠a | (a,unknown)∈regions(f,σ)}))}") #linebreak()
  #raw("regions(f,σ) = storage-regions(σ.h ⊎ σ.h?) ∪ extra-regions(f,σ)") #linebreak()
  #raw("storage-regions(data_at(a,T,v)) = {(a,width(T))}") #linebreak()
  #raw("storage-regions(undef_data_at(a,T)) = {(a,width(T))}") #linebreak()
  #raw("storage-regions(predicate chunk) = ∅")
]

// R5/R8：前置／事实／frame VC 均冻结原 σ₂；事实 VC 不含程序运行或 callee safety。
分配元数据只由 Ensure 的 Fresh 分支导出，不按函数名注册。`lower-Fresh` 的统一返回值接口要求每个非空返回分支都保证相应 Fresh；否则逐后置分支使用实际 Fresh 效果，适用 `FreshContract.fresh_contract_facts`。可空统一接口采用 `nullable_fresh_contract` 和上述带守卫的 facts；进入成功分支后可去掉空值守卫。内部路径继续检查 post-facts-goal，外部效果只对无内部代码的已声明过程可信。区域只取实际存储地址／范围；指针单元的值、字段的整个父对象、空数组及带缺口数组的外包区间均不额外提供存活证据。width 使用逻辑单元，字节布局另需对应证明。

// R8：入口证书不是用户可假设的纯事实。
内部 Fresh 证书相对于函数入口。入口的分配域扩展证书由自反性建立；Fresh 调用经 `fresh_contract_rebase`／`fresh_contract_survives_extension` 组合。普通未知调用及循环切点遗忘这些证书，不能只因存在 Fresh 注解就补回。实现的正向后置分支直接使用其 Fresh 效果，不在空返回分支加入非空／分离事实。

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ₁,/*@ φ₁ which implies φ₂ */,Q) =") #linebreak()
  #raw("  consume(σ₁,φ₁,λσ₂. produce(σ₂,φ₂,λσ₃.") #linebreak()
  #raw("    σ₄ := update(source_code,σ₁,/*@ φ₁ which implies φ₂ */,σ₃)") #linebreak()
  #raw("    σ₄.𝒱 += addcheck(σ₁,loc(φ₁ which implies φ₂),σ₄/𝒱)") #linebreak()
  #raw("    Δ := select-owned(σ₄)") #linebreak()
  #raw("    σ₄.𝒱 += addcheck(σ₄,loc(φ₁ which implies φ₂),subowned-goal(σ₁.τ,Δ))") #linebreak()
  #raw("    Q(restore-owned-and-seen(σ₄,Δ,σ₁.τ))))")
]

#pagebreak()
== 循环

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ₁,")#text(fill: rgb("245ba7"))[#raw("/*@ Inv Assert φ̃ */ while (e) {s}")]#raw(",Q) =") #linebreak()
  #raw("  σ₁.𝒱 += addcheck(σ₁,loc(e),loop-resource-goal(σ₁,s,X))") #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[#raw("σ₂ := havoc(σ₁,X)")] #linebreak()
  #raw("  ")$"res"_"body"$#raw(" := well-formed(") #linebreak()
  #raw("    ")#text(fill: rgb("245ba7"))[#raw("σ₂[isHybrid := false,η := ∅,h? := ∅,h := σ₂.h ↾ σ₂.γ(L)]")]#raw(",φ̃ ∧ e,λσ₃.") #linebreak()
  #raw("      exec(σ₃,")#raw("s")#raw(",λσ₄.") #linebreak()
  #raw("        eval(σ₄,e,λ")$sigma_e$#raw(",_.") #linebreak()
  #raw("          consume(σ₄[")#text(fill: rgb("245ba7"))[#raw("𝒱 := ")$sigma_e$#raw(".𝒱")]#raw("],φ̃,λσ₅.") #linebreak()
  #raw("            success()))))") #linebreak()
  #h(0pt) #linebreak()
  #raw("  ")$"res"_"after"$#raw(" := eval(σ₁,e,λ")$sigma_e$#raw(",_.") #linebreak()
  #raw("    consume(σ₁[")#text(fill: rgb("245ba7"))[#raw("𝒱 := ")$sigma_e$#raw(".𝒱")]#raw("],φ̃,λσ₂.") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("σ₃ := havoc(σ₂,X)")] #linebreak()
  #raw("      produce(σ₃,φ̃ ∧ ¬e,Q)))") #linebreak()
  #h(0pt) #linebreak()
  #raw("  if ")#text(fill: rgb("245ba7"))[#raw("σ₁.isHybrid")]#raw(" then") #linebreak()
  #raw("    if ¬")$"res"_"body"$#raw(" ∧ ")$"res"_"after"$#raw(" then") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₁,loc(e),¬e)")] #linebreak()
  #raw("    return (¬")$"res"_"body"$#raw(" ∨ ")$"res"_"after"$#raw(") ∧ (")$"res"_"body"$#raw(" ∨ ")$"res"_"after"$#raw(")") #linebreak()
  #raw("  else return ")$"res"_"body"$#raw(" ∧ ")$"res"_"after"$ #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("well-formed(σ,φ̃,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("HFORMULA")]#raw(" → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #raw("well-formed(σ₁,φ̃,Q) = produce(σ₁,φ̃,λσ₂.") #linebreak()
  #raw("  produce(σ₁[π := σ₂.π,ν := σ₂.ν,𝒱 := σ₂.𝒱],φ̃,Q))") #linebreak()
]


// R6/R10：保留原失败恢复；两次生产不累积所有权。
havoc 仅 fresh 化 X 中 owned 内容，同时清空 η、移除不能证成与 X 不相交的 h?，保持地址、τ 的 seen 部分、旧符号上的 π 和全部 VC。well-formed 第二次从原资源及 τ 开始，只继承 π、ν、VC。

== 局部资源检查

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("Tag(τ,w;O,S) := h_owned 在 O 上成立 ∧ h_seen 在 S 上成立") #linebreak()
  #raw("                 ∧ O # S ∧ O∪S ⊆ permission(w)") #linebreak()
  #raw("call-frame-goal(σ,ret,pre) := ∀O,S,R.") #linebreak()
  #raw("  Tag(σ.τ,w;O,S) ∧ Tag(ret,w;R,S) ⇒") #linebreak()
  #raw("  ∃L⊆O. supported(pre,w,L) ∧ L # (R∪S)") #linebreak()
  #raw("post-facts-goal(σ,ret,post,F) := ∀O,S,R,w′,P.") #linebreak()
  #raw("  Tag(σ.τ,w;O,S) ∧ Tag(ret,w;R,S) ∧ protected(w,R∪S,w′)") #linebreak()
  #raw("  ∧ post(w′,P) ∧ P⊆permission(w′) ∧ P # (R∪S) ⇒ F") #linebreak()
  #raw("subowned-goal(τ,Δ) := ∀O,S. Tag(τ,w;O,S) ⇒ ∃N⊆O. Δ(w,N)") #linebreak()
  #raw("live-regions-goal(A) := ∀(a,n)∈A.") #linebreak()
  #raw("  a=null ∨ (n≠unknown ∧ n>0 ∧ live(w,a,n))") #linebreak()
  #raw("         ∨ (n=unknown ∧ allocated(w,a))")
]

`#` 表示权限分离；w、符号赋值和逻辑实参由冻结 VC 绑定。supported 使用同一逻辑足迹并检查 NL demand；protected 保持所保护内存、权限及调用者环境。loop-resource-goal 是所选 retained 在词法写范围及 supported 调用下的局部资源条件，不量化程序运行或整程序安全。

// 准确定义：ObservedSupportedCallFrame.observed_call_frame_goal；
// CertifiedObservedFactContractCall.observed_post_facts_goal；ObservedRewrite.rewrite_subowned_goal；
// SupportedObservedLoopResources.supported_loop_resource_goal；CertifiedAllocationRegions.live_regions_goal；
// SupportedSourceExit.supported_exit_goal。这里省略固定的 pred/nl/实参/选择器参数。


#pagebreak()
= verify：函数契约与混合 VC

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("verify(function f) =") #linebreak()
  #raw("  𝒱_f := ∅; σ₀ := canonical-parameter-entry(formals(f))") #linebreak()
  #raw("  θ := bind-formals-to-entry-values(σ₀)") #linebreak()
  #raw("  res := well-formed(σ₀,Require(f),λσ₁.") #linebreak()
  #raw("    well-formed(σ₁[isHybrid:=false,η:=∅,h?:=∅,") #linebreak()
  #raw("                    h:=σ₀.h,τ:=σ₀.τ],Ensure(f),λ_.success())") #linebreak()
  #raw("    ∧ exec(σ₁,body(f),λσ₂.") #linebreak()
  #raw("        eval(σ₂,return-expr(f),λσ₃,r.") #linebreak()
  #raw("          cleanup-parameters(σ₃,λσ₄.") #linebreak()
  #raw("            consume(σ₄,Ensure(f)θ[__return:=r],λ_.success())))))") #linebreak()
  #raw("  return res ∧ all(checker,𝒱_f)") #linebreak()
  #raw("") #linebreak()
  #raw("verify(predicate p) =") #linebreak()
  #raw("  require scoped(body(p),formals(p))") #linebreak()
  #raw("  𝒱_p := ∅") #linebreak()
  #raw("  σ := empty-predicate-context(formals(p))") #linebreak()
  #raw("  σ.𝒱 += addcheck(σ,loc(p),declaration-support-goal(p))") #linebreak()
  #raw("  res := well-formed(σ,body(p),λ_.success())") #linebreak()
  #raw("  𝒱_p += addcheck(σ,loc(p),declaration-exposure-goal(p))") #linebreak()
  #raw("  return res ∧ all(checker,𝒱_p)")
]

// R9/R10：同一参数槽分配／清理与返回值；曝光证书在 body 检查后加入。
declaration-support-goal 对全部实参认证 NL demand 落于该声明逻辑足迹；declaration-exposure-goal 对全部良构实例化认证自动 cases、读取轨迹和 seed 的忠实表示及局部解析。两者不包含程序安全性结论，分别采用 SupportedPredicateDeclarations／ExposedPredicateDeclarationCheck 的定义。

checker 必须满足 `checker(v)=true ⇒ vc_valid(v)`；canonical／实际 check 可靠，NL 满足 locality／demand，启用的 precision 认证可靠，updater 在真实后状态建立输出 NL。外部过程满足声明契约及前缀安全；内部契约和调用安全由检查推导。内存模型为 typed logical slots，C 实现对应和其余可信接口见末节。

= 程序点查询的条件性前缀剪枝

原生 `DemandQuery.c` 在完整 PSTree 上构造控制图，在操作前／后边界枚举当前及待执行上下文。仅在没有上下文还能到达目标时结束查询；无关 continuation 可先移除，其已经生成的证明义务仍保存。结果为 `query_conditional`，不能作为 verify 的成功结果。

`DemandPrefix.v` 定义具体步关系 step、图边 edge、配置位置 location 以及目标 target。局部对应前提为每一具体步均映射为图中有限路径；relevant(s) 表示 location(s) 可以到达某个目标。在此前提下，`target_prefix_retained` 保留每一具体目标前缀，`discarded_state_cannot_reach_target` 排除被剪状态的目标到达，worklist 两个结论要求过滤器不丢弃任何 relevant 上下文。`source_prefix_retained` 将具体端实例化为既有 `ProgramPrefixMachine`，无需添加全局公理。

这些结论尚不认证 C 的 PSTree 图生成、全部 pending 槽枚举或循环摘要对应。原生在所有声明不变式 case 已产生抽象 continuation 后可以剪去回边；其初始化／保持性仍是未生成或未证依赖。derived 标志不能代替其证明。应将查询理解为依赖这些摘要及 callee contract 的条件性状态。跨事件 updater、延迟恢复、增量缓存与分支调度仍需各自的完整证明和原生对应。

#include "records/soundness-rule-amendments-20261031.typ"

= 生命周期清理与 pending 的原 PRE

== 只读表达式后的当前 NL

fragment 在条件／switch 表达式前仍先刷新。新的原生 guard 遍历全部 Cexpr 操作数；排除调用、字符串、已见 volatile 的输入及 PRE／POST 的 pending／effects／barrier／fragment，要求旧 NL 与 construction NL 相同。通过时仅保留当前 NL，不宣称 PRE／POST 符号表示相同：读取产生的新逻辑变量、H?、pure 精化及所有权限／类型／安全性 VC 均继续执行。step／point 和 gradual 原规则保持；条件中的调用不能沿用该快捷路径。

`NoUpdaterProjection.v` 新增 mode read／read_answer／eval 的 eta 不变性，以既有 eval_sound 实例化 Executing：存在与旧符号一致的扩展 valuation，输出状态及求值仍在同一 world，不需要新增 NL oracle。另证明全部输入 VC 和条件／短路组合 VC 日志保留，无效输入义务不能被成功表达式隐藏。它不是任意 C 前端的完整证明：Cexpr 分类、qualifier token 记录、布局、逻辑名字及 world 表示仍须对应，特别不能把丢弃的 volatile 限定符当作只读证据。

原生旧 `RemoveMemPermission` 仅按地址语法树移除 H?；callee 返回值即使已由 pure 等式证明等于退出局部地址，仍可能保留旧 H/H?。它还把移除 H? 的布尔值当作普通所有权消费成功，遗漏 ScopeExit 权限义务。源 `leave_one_cps` 本来就通过 consume_storage 消费权限，不支持这两个捷径。原生修正区分正式 frame 与条件性权限，实际消费无所有权的 escaped local 仍需 ScopeExit 义务；在后者中，两种 heap 的可能别名都需要失效处理。已知分离的缓存保持，未知 collateral 隔离为本 scope 事件的 pending，而不是无差别删除。进入清理时先退休旧 pending，清理中新产生的候选和全部退出 footprint 则保留到 updater 与原 PRE 的 FrameRetention。

`DelayedFrameRetention.v` 新增八条结论，将 release 的 memory／permission 投影到旧环境使用已有 traced_frame，再对当前的局部绑定单独要求 symbolic_models。已结束逻辑 slot 的别名不可能保持原资源；release 事件使旧保留证据永远失败，后续地址重用不能擦除历史。未命中生命周期 footprint 的 H/H? 可分别在原冻结 PRE 的保留义务下恢复，H 不失去分离、H? 不升级。入口已拥有的地址不能相对该入口 Fresh；free 后的新调用可有 call-local Fresh，但不能跨非单调前缀重定基到函数入口。上述结论使用逻辑 slot；C 字节范围、完整对象身份／分配 generation、任意库 free/realloc 及原生表示仍是未证对应。

= 局部 updater 转换的 memo

`UpdaterTransitionMemo.v` 的 key 是实际 before 状态、write_event 和 after 状态。已计算 NL 携带原 updater 的计算等式；既有 `write_updater_sound` 对 code 元数据全称量化，故在相同局部转换和相同 NL／谓词解释下，其 NL 在当前写后 world 成立。替换后的 updater 继续满足原 soundness 接口，miss 沿用原调用；symbolic components 与 incoming VC 不变。该证明没有把字符串、hash、打印断言或版本号公理化为语义值。

原生 `--updater-cache-dir` 不复用 C 执行，使用完整预解析和私有输入快照，仅投影已解析简单赋值／return 的十进制字面量在提示上下文中的副本；真实语句与 PRE／POST／有序事件保持。声明／initializer、类型、条件、Inv／Assert、全部函数契约、include 查找和策略仍版本化。显式 adapter 接口要求不依赖被省略的未来字面量及版本元数据，NL 解释保持；直接读取完整源文件必须列为完整依赖。pending 请求始终重新调用 adapter，不缓存其恢复提议。有效 NL、当前 C 路径和全部未证 VC 仍为后续检查义务。原生投影充分性和一般代码编辑的恢复状态对应尚未证明，完整 goal 不因本模块七个局部结论而完成。

= 独立分支账本与有界原生调度

`NativeBranchScheduling.v` 的 `fork_branch` 在条件过滤后，让两个 continuation 各自使用原入口 ledger；再连接两侧 ledger，沿用既有 `combine` 的条件性检查。原串行 `BranchCPS.branch` 把真侧 ledger 传给假侧，故不能仅从 continuation 保留日志就声称两者结果逐字相等。本模块直接证明独立账本规则的两侧 soundness，并要求全部合并 VC 有效；被忽略或无效的子任务义务不能由父任务成功替代。

调度的任务是实际 `source_continuation`，包含源语句、状态、新鲜名供给、原 VC 和剩余 continuation；调度置换保留每个结果，每个 worker 及其入口的 VC 都属于全局账本。结合既有 `source_resume_sound`，任一相关任务在各原接口和全局 VC 有效前提下满足源 CPS 的 execution_result。共享供给的一步为 `id=max(global,local)`、`global=id+1`，证明连续分配严格递增；C 中溢出直接失败。

原生仅在完整函数 AST 的其他运行时槽均为空时分裂已有两侧状态，否则继续串行。fork 发生在条件求值／过滤和 safety witness 之后、分支 updater 之前；各进程保留私有内存与 solver，上述 ledger 在聚合时按 task_id 留存，完整 witness 和所有 pending 义务不被计数汇总掩盖。新逻辑名／候选 ID 用共享原子供给，未来路径名带任务范围；输入 OFD 在子进程重新打开并恢复偏移，输出及 SMT／JSON dump 指向各任务目录。函数与分支共享执行许可池，updater 使用独立池，排队根任务在 Popen 前申请许可。

这些局部证明没有认证 C 栈、PSTree 槽完整性、pending 原生注册表、路径字符串、文件与 OS fork／原子操作。原生／逻辑表示关系、一般源语言覆盖、逐步／片段完整对应及分支与缓存 continuation 的组合仍未完成；回归通过不替代这些证明。查询及普通 launcher 的分支结果保留条件状态，不自动宣称程序验证通过。

= 传递的函数体证明依赖

独立路径 updater 补充：`NativeBranchScheduling.v` 的 provider-only 部分将已完成 C 转换的请求及其 NL 回复分别建模。ticket 唯一时，回复完成列表的任意排列保持 lookup；按原请求顺序 collect 得到相同的完整 option 列表，缺失回复保留失败位置，不取兄弟路径的结果。接受回复要求完整语义 request 匹配；在固定可靠 updater 的计算等式前提下，收集事实满足原 write_updater_sound，并等于原串行 update_write，普通／乐观 heap、pure/local 及 VC 原样保留。request 绑定本身不证明 NL 正确。

原生 opt-in `--path-updater-jobs` 只对无 pending／H?／fragment／barrier、非祖先路径及无顶层对象别名的叶任务启动 provider 进程；C 语义仍在原 worker。每条请求私有环境及 stdout，应用前重建并逐项核对全部环境／命令，协议再验证完整 envelope；按原路径次序应用。进程所有权／描述符、路径独立性、打印与语义 request 表示、effect／pending 对应仍是未证原生接口；本结论没有认证任意模型回复或任意 C frontier，也未把进程 fork 当作符号执行状态复用。pending 和不满足 guard 的任务沿原串行规则运行。

`TransitiveImplementationDependencies.v` 将直接 callee 的版本待办扩展到观察到的调用图闭包。有限闭包证书保留根与每条已知出边，因此包含每个可达目标；任一后代 revision 改变，都会使祖先的闭包版本不再匹配，即使祖先自身 revision 没有改变。全部新建和失效工作仍为 unproved。常量转发例子进一步证明：父实现模板不变，helper 的行为改变后，父的旧结果契约也可能为假；父函数体 hash 相同不能充当契约证据。

原生完整结构为调用记录补充名称绑定类别：未被局部名称遮蔽的函数名、间接表达式，以及尚不能解析的名称。局部／参数函数指针不能因与全局函数同名而被当作该函数；函数范围的保守遮蔽集合保留可能的全局候选，同时保留目标解析待办。源文件和 header 内可用定义的所有已知调用参与闭包，递归图由 visited 集合有限遍历；外部未解析的函数体及间接目标不被视为完整图。

查询从冻结字节和原生结构记录函数声明、函数体及上下文版本，并在独立 ledger 中刷新父／后代证明待办。外部实现 registry 可为间接 helper 提供当前文件版本，但不自动解析其全部传递调用。未被 native 或 adapter 读取的外部 helper 修改可复用 caller 的条件状态及原 VC，并更新祖先证明工作；同翻译单元修改仍会失效，尚无一般编辑前缀复用。此过程不接受函数体证明，不提升任何 VC 状态，不制造程序验证成功。

闭包提取、名称绑定、源范围及 hash 的充分性仍是原生对应接口；上述 Coq 结论没有把元数据公理化为源 C 语义。原 `ImplementationDependencies.reused_caller_sound_for_current_implementations` 仍要求当前 implementation interfaces 和全部原 VC 有效。新增内容不修改该 soundness 规则，也不以版本待办替代它的语义前提。

== 写前读取的多输入与证明依赖补充（2026-11-04）

原生对合流后的每个直线输入独立执行地址／右值读取，分别保留 witness 与 cut，绝不只处理首个输入；每个 witness 使用自身冻结的 NL 和 source location，结束后恢复外层 context。proof_id 标识包括非 bridge 的 NL 检查，复制／合流保留原身份与原依赖，不在 merge 位置重建；原 PRE／cut 已冻结的手动 safety、读取和 NL 检查均进入前缀依赖，未来函数出口模板不作前提。FrameRetention 显式连接这些前件，且不同候选使用不同 demand 身份。

PreWritePrefixPaths 用实际 assignment_prefix_retention 构造 all-required-inputs 收集器：即使一个输入失败也收集后续输入，成功要求全部成功。七条结论保持入口／每个 worker 的 VC、抽取实际执行 receipt、保留无效入口义务，并由被建模的成员输入导出同 world cut 与绑定的保留目标。原生不一致路径剪枝、C AST／类型／地址／fresh／solver／effect trace 和 proof ID 运输的完整对应仍待证明；本结论不把这些接口当作已经闭合的实现证明。

== 冻结估值下的符号效果补充（2026-11-04）

DelayedFrameRetention 及前述前缀结论对具体 memory_event 列表成立；它们本身不能说明原生符号 FrameGoal 的翻译。若候选地址为 a、写地址为 b，冻结 PRE 只知 a 不等于 b，则每个估值下的符号写 b 都安全；把某估值的 b 提前固定为常量后，再对全部其他估值检查，通常产生更强且不成立的义务。SymbolicFrameRetention 将效果解释置于 VC 的冻结 rho 量词内部，与候选使用同一 rho，具体列表仍是常函数特例。闭合反例分别建模 a=1,b=2 和 a=2,b=3：符号写 b 的义务有效，但把首个 b=2 固定后，另一模型中的候选恰在 2，固定效果义务无效。这说明翻译衔接缺口，不是旧具体事件定理错误，也不授权绕过原 PRE／scope 守卫。

SymbolicPrefixPaths 从实际地址／右值 CPS 答案选择候选和后续效果，将当前 Wrote 的地址强制绑定为真实地址答案，保留真实 RHS 值与全部读取／安全 VC。全部输入收集器保留失败后的其余工作和全部日志，成功要求每项成功；成员恢复定理由同一 cut 估值导出地址、值与保留目标，再接实际 concrete_write 和完整后续 trace，不另授予保留前提。两个模块共二十一项闭合检查，不引入写后新 NL 前提。效果函数与实际执行 trace 的对应仍须提供；新符号的后续扩展、字节／类型／布局投影、allocator／free／realloc／地址重用及完整原生对应仍是未完成接口，不能把这些源模型结论称作全部 C 的实现证明。

== 原生字段与字节范围补充（2026-11-04）

原生诊断表明，不同未知基址的同 struct 不同字段仍被旧捷径无条件视为分离，旧 H? 在写入／消费后直接保留且没有 FrameRetention。现在无论字段身份如何，HybridFrameApartGoal 均产生编译器布局的半开区间分离式 end(a)≤begin(b) 或 end(b)≤begin(a)；失效处理也只接受实际空间 frame 或已证明的字节分离。已知重叠不能恢复；未知关系先隔离，disjoint 提议须保留冻结原 PRE 的独立义务，unknown／遗漏不能恢复。固定旧输入不改 contract，并补充同基址、明确区间和真实旧目标 Fresh 的正例。原 gradual 投影的更宽字段身份保留也相应修正，仍为独立零 updater 模式。

ByteFrameRetention 的字节 world 以显式类型／宽度映射和全部跨度字节的解码函数投影到既有 typed-slot world。效果投影用已有 consumed-footprint 事件表示“其任何字节与效果相交的 typed cell”，不能只记录写起点；字节 frame 因而导出实际跨度的 typed trace 和冻结 H／H? 恢复。原生 apart 式导出区间分离，并连接 observed cell 的保留目标；有正宽度时反向也成立。闭合反例说明不同起点仍可部分重叠、不同字段偏移在不同基址可碰撞、Fresh 避开邻近字段仍可覆盖实际目标。范围的支持变量在 cut 内时，后续 fresh 扩展不能重绑定效果。十三项结论没有新增公理；实际布局提取、类型／宽度／解码与本机内存的对应、执行 trace、allocator generation 及完整原生 refinement 仍须证明，类型／解码参数不是已经完成的 C 前端证明。

== 冻结证明账本补充（2026-11-04）

此前仅 provisional B bridge 进入普通依赖列表，会漏掉已冻结的手动 read／safety 与 check-NL；写前前缀专用依赖并不能补齐普通 FrameRetention。现保留既有 B 引用，并对原生续算统一捕获已经冻结的 O proof debt 身份；未来未绑定模板和完成的出口检查不作为前驱。首次绑定 NL 模板时捕获实际现场依赖，之后复制／合流保留冻结身份和依赖；不能用空模板覆盖已绑定记录。函数出口只在实际出口绑定当前前驱，不能反向成为先前读取或保留的前提。

检查还复现了同一 checkpoint 后不同路径 legacy 字符串相同、原 proof ID 碰撞的问题。现在 live B 身份包含路径，O 在首次 native PRE／POST／aliases／trace／source 绑定时取真实冻结内容；已冻结副本的后续合流不重建身份。它们仍仅标记未决证明工作，不授权资源恢复，也不替代 checked-input 绑定或 Coq 证书。新增原生图检查覆盖引用存在、自引用、所有 B 别名及 O 身份的环、分支／循环／片段／出口。此改动加强证明运输元数据，不增加源 CPS 推理规则或公理；既有全原始 VC 有效的前提保持。原生图提取／冻结顺序和源语义的完整对应仍未闭合，不能把回归图通过称作该 refinement 的内核证明。

== 查询与缓存的依赖图拒绝条件（2026-11-04）

结构图检查现接入查询、结果缓存及普通 launcher。每个任务独立解析 O 身份／B 别名、原生 coverage 引用和依赖边，保留完全相同的公共前缀副本；缺引用、冲突身份、歧义别名或环拒绝完成标记与成功缓存，但不删除观察状态／原始 VC。缓存从 raw native ledger 重算图，不信任存储的 valid 标志，检查器源码也进入 runtime 版本绑定。legacy 无 O 的 bridge-only 导出明确标记，不假称完整冻结身份；图结构合法仍不能推断遗漏的语义边或证明任一 VC。此改变只加强外层接受条件，未改变 CPS 规则、原始 VC 或证明有效性前提；原生运输与源语义的完整对应仍是接口。


== 多版本编辑切点的组合边界（2026-11-04）

forkedit 7 在有界 checkpoint 池保留各自完整依赖与历史。旧节点只比较原 AST／私有字节并准备 capture，fork 后子节点才调用原 Bison grammar、修改 AST 与源码环境；拒绝不消耗父节点 parser／fresh 状态。晚切点已执行的编辑可拒绝并尝试较早保留切点，显式 hint 只选择指定项。源版本／残余、目标、history 与观察字节匹配才可重放；原子项和多版本子项并存，祖先淘汰不破坏完整子 continuation。

若只修改未进入的未来语句且请求同一实际切点，子进程在不执行新 C 步骤、不调用 updater 的情况下重新导出该切点，保留原 prefix journal／VC provenance，并绑定新私有后缀。旧 pending／效果／fragment／FrameRetention 守卫不放松，原 VC 不得升级。此接口不覆盖一般 CFG 插入删除或跨版本 pending 迁移。

EditedCheckpointFork 的十四项闭合结论组合真实 source continuation 与 checkpoint store，证明父项保持、当前子项发布、淘汰后计算、实际 residual 匹配与所有 alternatives 旧债务保持；安全结论仍要求当前 cut 模型、原 checker／NL oracle／scoping 及最终 VC 有效。SourceExec.statement 的 residual 仅含赋值／顺序／条件，不因原生调用回归通过而增加 call／return 构造；更大程序控制需其 program 语义及当前前缀／cut 对应。OS COW／fd、C parser／类型／环境／堆栈与完整依赖声明对应仍为显式未完成接口。


== 一般 callee 实现编辑的条件观察（2026-11-04）

显式 reuse-callee-implementations 将只读 caller 观察复用扩展到其他函数体内的声明／分支／循环／调用／return／内部规约修改。完整当前 native prepass 继续执行，原生拥有的非选中函数 body 之外全部源码、选中 caller 的完整 CFG／位置、公共 contract／类型／谓词和其他输入依赖保持严格。混合 adapter 必须单独声明 contract-context-transition.v1；原 updater 也已收到省略非选中实现、明确仅假设其 contract 的上下文。旧 literal／statement 声明不授权新投影。无法投影时保留当前完整原背景并重新执行，不伪装省略成功。

观察保留旧状态／名称／完整 VC 的原 provenance，不构造当前 native state，不把旧 ID 提交给新 updater，也不重绑定 checker prompt。非选中函数新增局部变量可能改变新冷查的符号编号；回归用同一个单射重命名核对全部路径、嵌套快照、VC 语义和 proof／bridge／manual-VC 边，而旧真实 ledger 不改写。当前 body 与 transitive call proof jobs 独立刷新，新增 callee 也保留未证任务。pending／FrameRetention 跨版本仍拒绝。

ImplementationDependencies 的已有定理不限常量函数体，仍要求实际 semantic caller context 相同、当前实现满足其 contract、当前 cut 模型／oracle／checker／scope 及全部旧 VC 有效。新 native 字节／CFG 投影、类型／作用域／名称分配与该语义前提的对应没有由有限回归证明；完整 G8 表示接口和一般当前前缀编辑、pending 迁移仍未完成。本功能不增加核心推理规则或公理，也不以 caller 命中宣称新 callee 已验证。


函数体全局注解投影守卫（2026-11-04）：原 candidate 会把 body 内的 Import Coq 与实现一起省略，但原 ptrans 的命令处理实际修改 env.persist。真实 native prepass／缓存命中反例留档；新投影只可省略显式局部 Inv／Assert 注解，其他注解命令保留完整原背景并重执行，不能用 C 花括号假定 QCP command 局部化。ordinary comment／string 的命令字样先按字面量跳过。此为依赖接受条件加强，不新增源规则／公理；一般 native 作用域／投影对应仍未证明。


== 未进入条件编辑与前缀证据冻结（2026-11-04）

独立 resume-condition-edits／forkedit 9 策略在保留的 clean AFTER cut 后，只允许同级尾部首个未进入 if 的单物理行 header 修改；全部未来尾部及分支后继未访问、guard 未翻译，body／拓扑／其余输入严格相同。条件可改变可达性，所有当前可达 alternatives 重新执行。父进程独立核对原 raw AST 范围及全部私有字节，只有子进程从新快照经原 Bison grammar 得到恰好一个 PP_IF 并提交；虚拟 scope 的 header 末 token 位置随宽度变化，实际操作位置不投影。宏历史、注释／指令／volatile、pending／effects／fragment／barrier／历史 FrameRetention 拒绝；物理位置假设不适用于 line remapping，原生所有编辑模式均拒绝已 remap 输入。混合背景投影须单独完整 static-context-condition-transition.v1 声明，真实事件／PRE／POST／版本不省略。

观察 fork 前只把原生 witness 转存至实际 formatter，保留 WitnessInfoCreate 标记 json_emitted 后的完整结果；不丢弃临时值、不在 live parent 调用 checker／updater、不合入 path 断言。manual coverage／检查继续由普通 observer exporter 进行。残余 manual VC 的 B alias 以冻结 manual identity 与实际 O identity 绑定，避免后续导出路径改变同一前缀别名；旧二进制无源码修改反例单独留档。原始公式／快照／依赖边仍在，历史 prompt 归档；当前 checker 输入变化继续失效旧 verdict 并重建 prompt，不能为保持字节相等而复用过期判定。

此功能不新增 source 推理规则或公理；已有 ContinuationReuse／EditedCheckpointFork 对实际 SIf residual 的结论仍要求当前 cut 模型、checker／oracle／scope 和全部最终 VC。LiteralEditBytes 的通用批量字节／LF 位置结论可作有限实例，十进制解析结论不证明任意条件 AST；原生 guard 内调用不因回归通过而成为小 SourceExec 的构造。完整 C parser／类型／绑定／堆栈／COW 对应、一般 CFG 插删／pending 迁移与真实模型质量／性能门槛仍未完成。


已完成查询中的错误路径 NL（2026-11-04）：旧 checkpoint-introduction 冷实验 row175／链表 point2／第三次 fragment+branches+paths 的 p4 原生 LOCAL／SEP 将 h2 绑定至 v_578_free，PROP 明确该值等于零。正确绑定请求及 computed POST 都含该事实，实际响应却断言此路径 h2 非空并已执行 ptail 更新，且错误句出现在完成目标的 p4 NL。p5 的非零事实不能作为 p4 前提；未发现请求重绑定或原生路径合并错误，也未由此宣称未证 VC 变成已证。该54/54、P95约104.162秒历史 arm 的质量 gate 因实际反例失败，原始计时／源码／回复不改写。BranchCurrentness 独立子项目九项闭合检查及 coqchk 建立可满足的 null-local slice、错误 NL／VC 矛盾及已有 call-frame／SourceExec false-branch 结论；英文解释和 native 名称／slot／void-call 对应分别人工审查，不冒充全部 C refinement。通用 adapter 提示新增当前路径 guard／nullness 对照与禁止从未选源码分支推导执行历史；这不是语义验证器、没有新的模型有效性证据，不增加源规则／公理。


== 无关字面量修改后的完整查询前缀复用（2026-11-04）

独立 reuse-unexecuted-literals 在当前完整 native 预解析及全部输入捕获后，重建保守 CFG 的全 entry-to-target 切片；只可投影全部 required node 之外、独占物理行的 canonical 非负 int32 普通 name=integer 赋值。声明／类型／contract／Inv／调用／控制及其他字节严格，后方操作如经回边可到目标仍为依赖；不以源码先后或缓存的 control-slice JSON 代替重建。任一原生输入有 line remapping、main 有 splice／trigraph 均拒绝。混合继续须原完整 static-context-transition.v1 与 memo，实际事件／PRE／POST 严格绑定；gradual 无模型。

复用只运输原始历史观察，保留全部到达路径、未证 VC、原 checker prompt／ID／updater 记录，不恢复 native 状态、不向当前函数入口 key 发布投影观察。当前外层 source／snapshot／结构及证明待办更新；pending／effects／历史 FrameRetention 跨版本仍拒绝。IrrelevantLiteralReuse 在两程序图模拟和所有相关位置实际 semantic step 相同的前提下证明双向所有目标 trace 相同，故全状态／VC 观察也相同；显式后方回边反例排除行号直觉。native CFG／literal／绑定及 adapter 声明到这些语义前提的对应仍显式，测试不代证明。未增加核心推理规则或公理，也不据此宣称任意 CFG 编辑、pending 迁移或真实模型质量／P95 验收完成。


== Gradual 的全部 NL 服务隔离（2026-11-04）

原生 QCP_HYBRID_NL_UPDATE=gradual 原只跳过 updater，继承的 external／llm／codex NL checker 仍可运行。e4e 旧版在直接 native、整程序 launcher、函数 worker 三条路径各触发本地记录 checker 七次；真实模型调用为零，原始反例归档。现原生 HybridCheckerMode 在 gradual 下返回无 oracle，mock verdict 同样不生效；launcher 在最终有效 updater mode 为 gradual 时显式传播 checker off，既覆盖显式参数也覆盖继承模式。显式配置混合 adapter 仍选择 external 混合模式，step／trace 的 checker 行为保持。

此修正保持原生所有 safety／type／permission／entailment 和原始 VC；与显式 checker-off 的完整状态／VC 精确对照，未知 MemoryRead 义务仍 open，精确符号程序仍可由实际符号检查完成。并未通过关闭 VC 获得验证成功。NoUpdaterProjection 的空 NL／符号组件／ledger 保持及 empty updater soundness 既有结论不变，不新增源规则／公理；环境／native 表示对应仍显式。独立 gradual 文档说明原路径 imprecision、H／H?／pending、生命周期失效及与 pinned GVC0 的对应／差异；历史81例trace对照不冒充当前全量pass，离线VC也不冒充已执行的runtime checks。真实混合模型质量／性能门槛继续独立。
