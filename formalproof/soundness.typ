#set document(title: "Hybrid QCP: Source CPS Soundness", author: "Hybrid QCP")
#set page(paper: "a4", margin: 20mm, numbering: "1")
#set text(font: ("Noto Sans CJK SC", "DejaVu Sans"), size: 10pt, lang: "zh")
#set par(leading: .65em)
#set heading(numbering: "1.1")
#show raw: set text(font: ("DejaVu Sans Mono", "Noto Sans CJK SC"), size: 8pt)
#let code(body) = block(width: 100%, inset: 10pt, fill: rgb("f4f6f9"), body)

#align(center)[#text(size: 21pt, weight: "bold")[Hybrid QCP：源 CPS Soundness]]

*证明状态：2026-11-01 的 R8 修复已接入同一完整源 CPS 定理。全部 989 个正式 Coq 模块完成全量编译及独立 coqchk；4530 项假设检查全部闭合。Fresh 的可空分配接口、事实守卫及入口证书组合已有内核证明，历史 987 模块审计另行保留。*

本报告以 `HybridQCPWholeSourceSoundness.hybrid_qcp_source_cps_soundness` 为最终结论。它证明经明确修正后的实际混合 QCP 源 CPS 检查器，保留全部原语句／断言构造、真实内部递归与外部计算、allocator facts／regions、实际参数初始化和返回清理。原规则并非未经修正便 sound；错误、反例、修正理由和原位置均有记录。

旧过程记录、历史模块数和当时未完成项保存在 `records/progress-through-958.typ` 及各批次 records 文件中，不再代表当前范围。原算法快照为 `records/original-semantics-20261031.typ`；现行规则已直接并入 `hybrid-qcp-semantics.typ` 主体，末节仅保留实现差异与可信边界。历史材料存放位置见 `records/INDEX.txt`。

= 最终定理与具体运行

#code[```text
verify_exposed_declaration accepts every predicate declaration
AND verify_declared_open_allocation_function accepts each internal function
AND trusted interfaces and ordinary well-formedness
AND finite actual initial world
AND one supported Require footprint, separated from arbitrary caller private
  => every finite real machine prefix returns or can take another step
  AND every real return has finite memory,
      restores the caller environment,
      preserves caller-private memory and permissions,
      and establishes an Ensure footprint separated from caller private.
```]

实际运行机是 `open_recursive_machine`，不是“存在某条安全运行”的关系。内部调用逐步执行原 CEK 配置，真实绑定参数、分配参数槽、执行完整体、计算返回值、释放同一参数槽并恢复调用者环境。外部调用保留真实外部配置、transition 和 outcome；不会被替换成一个原子的“存在返回值”步骤。

终止并非假设或结论。调用和 while 可以无限运行；每个自然数长度的真实前缀均受结论约束。`OpenForeignPrefixBoundary` 证明 spinning 安全且无返回、stuck 不安全、未声明调用不安全，并证明外部真实前缀和返回被忠实嵌入。

逻辑足迹、显式 retained／seen 与不可见 caller private 分别量化。caller private 不必有符号堆表示，可以与只读 seen 重叠；不得与实际 owned／移交足迹混淆。普通堆和乐观缓存不要求互斥；源可达缓存的存储形状是证明内保持的良构不变量，不表示普通堆只能包含存储或谓词必须 precise。

= 原 10 项验收与证据

以下对应导入对话的原 10 项清单；每项都接入同一最终定理。最终是否验收，以末节完整审计证据为准，不以模块数量换算完成百分比。

+ *状态对应。* `SymbolicState`／`ObservedReadPartition` 定义具体模型、冻结 VC、owned／seen／private；fresh agreement 和权限等价由实际 Coq 引理推导，未使用函数外延性公理。
+ *eval 及变体。* `Expressions`、`ConditionalEval`、`EvaluationHeapSound` 覆盖值、局部读取、解引用、运算、条件和短路。`AssignmentCPS` 与 `RecursiveLvalueExamples` 覆盖本地、解引用、递归字段及数组地址；未初始化的结构基值不被强行读出。
+ *produce／consume／heap-rem。* `ObservedSourceProduction`、`CertifiedTaggedSourceConsume` 及底层 storage／predicate／量词证明，覆盖同一次实例化、别名共享、匹配计划整体验证、所有权来源和非精确资源。原已接受匹配块未删除等反例及修复保留。
+ *分支与 VC。* `BranchCPS`、`LoopControl`、日志保持及 accepted-log 引理贯穿真实失败恢复、冻结前提和最终检查。失败路径日志不会被隐去，source guarded expression 保留原短路。
+ *完整混合公式与绑定。* `MixedClosure`、`AutomaticReadSourceCases`、源准备／实例化／反射及 source trace 引理处理 ReadAtom、嵌套 ReadNL、分离、析取、存在、条件及所有 bound expression。新鲜绑定不捕获原索引，NL 与资源使用同一见证。
+ *参数与入口分离。* `CanonicalParameterEntry`、`CanonicalCertifiedAllocationFunction`／`Entry` 从一次 canonical 检查导出所有实际参数，复用真实分配及同一清理地址，保留任意 caller private。
+ *完整 exec 组合。* `CertifiedAllocationTree`、`CertifiedAllocationTreePreservation`、`CertifiedAllocationTreeAdmissions` 处理全部原语句、嵌套 while、作用域、改写和字段／数组写入。循环资源由实际冻结局部 VC 及逐次已验证入口推导，不假设全局 EffectsActual／trace_scoped_heap。
+ *统一源展开。* 源读取、局部复用、共享、短路、存在、分支、递归谓词全部连接实际 CPS。`verify_exposed_declaration_coverage` 从接受的局部表示证书导出所需 source_exposure_coverage；该条件不再是最终可信编译器假设。
+ *函数／谓词声明。* `ExposedPredicateDeclarationCheck` 连接原 scoped／supported body 检查和局部曝光证书；`CheckedOpenAllocationContracts`／`Safety` 实例化内部最小返回与配置安全归纳。没有内部契约、allocator 保证、entry certificate、callee safety 或调用终止前提。
+ *端到端与 Typst。* 最终 `hybrid_qcp_source_cps_soundness` 组合实际开放机器、同一 supported 足迹、allocator／regions 和真实返回。必要的规则改动已并入规范主体，历史原因和原文另有归档；最终内核与源码哈希见复现节。

= 最后三个缺口的实际解除

*内部 allocator 与 Fresh。* 内部路径继续通过 `observed_post_facts_goal` 认证实际 facts，不假设内部 allocator 正确。R8 把外部分配效果改为 `nullable_fresh_contract`；调用的 allocation facts 保留空值守卫。`FreshContract` 证明正向 Fresh 推出全部合法区域事实，并证明入口证书的两种组合；`FreshContractExamples` 保留存储值、旧对象别名、缺少单调前缀及空返回反例。原 `concrete_allocate` 已证明为该接口的成功特例。外部 Fresh 契约仍是显式环境前提；C 前端的分支提取和字节布局不因此自动获得完整实现对应证明。

*声明 coverage。* `DeclarationExposureBoundary` 证明未绑定 BLocal 的旧声明检查成功且日志有效，但 coverage 为假。新 `verify_exposed_declaration` 在保留原 body 检查的基础上，实际检查该声明 cases／read traces／seed 的局部表示证书。最终定理因此从真实接受结果推导 coverage；没有删除 opaque、非 precise 或共享读取语法。证据见 `records/declaration-exposure-closure-20261031/`。

*递归左值。* 逐条对照原 403–410 行发现 l.field 不能总由读取 l 的内容后做指针运算表示。实际 Coq lvalue 现含 FieldLvalue／IndexLvalue，地址、scope、agreement、确定性、相关世界、ordinary heap 和所有效果分析均已扩展。未初始化基变量、字段链、数组和真实字段写入正反例在 `RecursiveLvalueExamples`；源码备份及全部依赖重编日志在 `records/recursive-lvalues-20261031/`。

上述新增目标都是局部资源、表示或纯事实 VC，明确定义中没有整个程序安全性／soundness 结论。它们加强原检查器接受条件，不能被叙述成原算法自带的性质；本工程不宣称验证器完备，亦不宣称原始未修正规则的所有接受结果保留。

#include "records/current-trust-interface-20261031.typ"

= 来源、边界与修正规则

参考本地 `slides/10.26/reports/paper/soundness-POPL2024/source/sections/` 中的 symbolic、soundness-eval、soundness-consume、soundness-produce、soundness-progress 与 soundness-preservation。适配后的模型、反例与证明均在本工程独立定义，不是原作者 Coq 工程的复制，也不是另一个 WP 参考模块的结果。

本目标的结论是上述 logical-slot 源模型的部分正确性与前缀安全。C 字节级对象布局、整数／指针实现、完整 UB、真实 VC 编码器和现有 C／Python／LLM 软件的 refinement 是另一个任务，不包含在本结论中。这里没有以该边界排除原规则中已列出的字段／数组、调用、循环、作用域、allocator、regions 或混合断言。

规范性改动已并入 `hybrid-qcp-semantics.typ` 主体；`records/soundness-rule-amendments-20261031.typ` 仅保留实现差异与可信边界。原文快照保留旧行号，合并前说明见 `records/formal-sync-20261101/`；详细历史记录见 `records/progress-through-958.typ`。

= 复现与内核证据

== 2026-11-03 执行器优化的局部扩展

`NoUpdaterProjection.v` 与 `DelayedFrameRetention.v` 已登记到统一编译清单和 Audit。前者证明空 NL 投影和表达式求值后的同世界分支选择；后者以不可变原 PRE 为恢复 VC 前件，连接既有写入／调用效果 trace，证明累计效果下的 H／H? 恢复、H 所有权分离、后续写入／消费阻断及恢复不改变 NL／VC。`retention_witness` 使用同一个原资源权限见证，不能用 POST 新 NL 回证原事件，也不能从末次事件推断整个前缀没有影响。

原生 `PendingFrame.c` 保存候选的独立 PRE／资源深拷贝、来源、路径、状态版本及源码／执行器绑定，单独累计效果，合并时交叉检查消费效果；实际 `FrameRetention` 从候选冻结 PRE 生成。测试覆盖快照不可变、活跃替换隔离、分支深拷贝、版本／路径拒绝、多次效果、合并消费与 H／H? 来源。其局部对应仍依赖原生符号值／资源／足迹到 logical-slot 模型的可信解释，尚不构成 C 实现整体 refinement。

该扩展没有改变既有源 CPS 主定理，也没有证明全部优化目标。原生跨事件片段更新、完整 free／realloc／Fresh／地址重用连接、缓存和续算仍需新增实现、证明及固定基准验收。2026-11-03 的上一轮扩展全量审计已通过：991 个模块编译及独立 coqchk 成功，4548 项假设检查全部闭合，无全局公理项。该轮源码清单和原始日志归档于 `records/program-point-20261103/pending-retention-20261103/full-coq-audit/`；它不覆盖随后新增的按需剪枝证明。下面的 2026-11-01 审计结果亦保留为历史证据。

原生按需停止现已接入：完整预解析后，图可达性与全部待执行状态决定是否停止／剪枝。查询明确保留未生成的循环保持性、callee body 及函数后缀依赖，不报告验证通过。`DemandPrefix.v` 在每个具体步映射到图路径的局部对应前提下，证明所有目标前缀及 pending 到达均被保留，并实例化既有源前缀机器；新增结论已经单独编译并通过独立 coqchk。此为证明基础，尚未证明 PSTree 图生成、pending 槽枚举及原生条件性循环摘要与该前提的完整对应。新增模块登记后，全量审计已重新通过：992 个模块、4555 项闭合假设检查、零全局公理项，全部 997 项源码清单哈希一致；独立 coqchk 成功。当前归档为 `records/program-point-20261103/demand-execution-20261103/full-coq-audit/`，不能用旧 991 模块记录代替。此形式化审计不认证尚未建立对应的原生优化。

```text
python3 formalproof/coq/check.py
```

*局部片段扩展。* `FragmentComposition.v` 复用既有 SourceExec 和 empty_write_updater，证明中间 NL 为空时的源 CPS 片段、末端单次 updater 重附 NL、符号资源／VC 保持及日志单调性。外部 updater 的语义及作用域接口显式保留；没有将执行安全或调度正确性作为公理。新增结论已单独编译并独立 coqchk 通过；加入新模块后的全量检查已通过：993 模块编译与独立内核检查成功，4563 项假设检查全部闭合且无全局公理项，全部源码哈希一致；日志归档在 `records/program-point-20261103/fragment-composition-20261103/full-coq-audit/`。原生首期仅接纳已知值且权限明确的局部标量赋值，其接纳规则／事件对应、跨事件 pending 和全部优化目标仍未证明完成。

检查器要求 `coq/*.v` 与 `_CoqProject`／FILES 完全一致，逐模块编译、打印全部登记假设，再运行独立 coqchk。它拒绝 Admitted、admit、全局 Axiom／Parameter、Abort、unchecked casts 及关闭 guard／positivity／universe checking；任何假设审计出现全局公理或闭合结果数目不符都会失败。

审计文件包括 `coq/build.log`、`coq/assumptions.log` 和 `coq/checked-sources.sha256`。最终哈希同时覆盖所有正式 Coq 源、原规范及修正附录、原文快照、检查脚本和项目清单。各历史 audit 目录保留其当时快照；不能用旧快照替代最后源版本。

*证明审计状态：PASS（2026-11-01，R8 修复）。989 个正式模块全量编译通过，独立 coqchk 接受 HybridQCP.Audit；4530 项 Print Assumptions 全部为 Closed under the global context，没有 Admitted 或全局核心公理。*

本轮日志、当前定理接口、输入哈希及实际 C 回归证据在 `records/r8-fresh-contract-20261101/`。`records/audit-987/`、`records/final-source-proof-20261031/` 保留 R8 前的原验收证据；不能将其中的旧源码／文档哈希称为当前输入哈希。

C 实现已移除分配函数名注册、指针存储值的存活推断、父对象范围扩张和带缺口数组外包区间的存活推断。Fresh 只在正向 Ensure 分支解释，空分支不加入成功分配事实；内部证书在普通未知调用及循环切点遗忘。专项回归覆盖真实解析／执行与错误证明拒绝；它们和 Coq 内核检查都不替代 C／Coq 执行器整体 refinement。

*跨事件 pending 扩展。* 原生 v2 片段在首个有效 PRE 冻结候选，后续明确 owned 写入累计效果，恢复前保留完整 FrameRetention 义务；需要候选的读取及生命周期边界先刷新。FragmentComposition 新增实际源语句到效果轨迹、重复足迹合并等价、末端 NL 与冻结 PRE 恢复组合结论。局部编译及独立内核检查结果以 pending-fragment-20261103 归档为准，上一轮 4563 项审计不覆盖此次新增结论。完整原生接纳／版本／Fresh 对应仍未完成。

本次扩展的统一审计现已通过：993 个模块编译成功，4570 项 Print Assumptions 全部闭合，零全局公理项；独立 coqchk 成功，998 项源码清单哈希全部一致。原始日志及清单位于 `records/program-point-20261103/pending-fragment-20261103/full-coq-audit/`。这不替代尚未完成的原生实现对应。

*结果缓存扩展。* PointResultReuse 从实际源 CPS context 及其完整语义依赖，证明计算复用、原 VC 保持及条件性源安全；日志有效性仍须独立提供。入口／fresh／ledger 变化不能复用。文件摘要与原生状态／语义值的对应没有公理化，adapter 依赖完整性仍为显式接口。原生目前缓存完整观察，续算及选择性重算尚未实现。新增局部编译与独立 coqchk 已通过，全量审计另行登记。

该缓存快照的全量审计已通过：994 模块、4578 项闭合假设检查、零全局公理项、独立 coqchk 和 999 项一致的源码哈希；记录在 `records/program-point-20261103/point-result-cache-20261103/full-coq-audit/`。这是下述别名引理增加前的历史快照。

*原生 union 别名修正。* 不同结构声明的 field ID 不能无条件当作分离；可见 union 祖先使用编译器字节布局，已知字节重叠不能被 C0 快捷规则或模型提议覆盖。候选恢复检查固定于原 PRE，同一结构正常字段保持规则保留。新增 aliased_write_has_no_old_observation 证明等地址写入不能保有旧的不同值；该局部证明不替代完整 frontend／ABI／C0 对应。对应 Typst 修正见主体“原生地址别名修正”节；最新全量审计结果须检查 `records/program-point-20261103/pending-layout-alias-20261103/full-coq-audit/`，不能直接套用此前 4578 项审计。

*原生续算的局部基础。* ContinuationReuse 将实际符号输入、残余源语句、fresh、ledger 和返回 continuation 一并作为语义依赖，连接 SourceExec 序列交接与剩余计算的条件性安全；原 VC 必须继续有效，全部 alternatives 均保留自己的义务。实际 program_configuration 的前后缀可串接，初始前缀安全在残余配置保持；剪枝丢失新目标到达的反例解释原生禁用残缺 checkpoint 的理由。局部 Coq 编译已通过，统一审计在新增模块后另行运行，不能用此前 994／4579 项结果代替。原生 fork／C 栈／fd／候选表示的 refinement 和选择性重算仍未完成，详见主体“完整上下文的原生续算”节。

该续算扩展的统一审计现已通过：995 个模块全量编译，4589 项假设检查全部闭合，零全局公理项；独立 coqchk 成功，1000 项源码清单哈希一致。完整审计输入及原始日志归档于 `records/program-point-20261103/native-continuation-20261103/full-coq-audit/`；上述原生 refinement 边界仍未解除。

*实现证明依赖扩展。* ImplementationDependencies 连接实际 ProgramExec 的调用方观察复用；当前函数实现的契约、updater 接口和原 VC 有效性仍是安全前提。相关 callee 全部保留当前版本的未证任务，变化只刷新证明欠账，不升级原生 VC；实际“返回零”实现改为返回一的反例说明同一 caller 抽象计算不等于当前实现正确。原生可独立版本化外部实现／回执并在语义输入变化时失效，仍需显式 registry 完整性与原生表示对应；同一翻译单元内的选择性重算及片段结果缓存尚未完成。新增模块的局部编译已通过，统一审计另行登记，不以先前 995 模块审计充当新结果。

该实现证明依赖扩展的统一审计现已通过：996 个模块编译及独立 coqchk 成功，4602 项假设检查闭合，零全局公理项，1001 项输入哈希一致。全部审计输入与原始日志归档于 `records/program-point-20261103/implementation-proof-reuse-20261103/full-coq-audit/`；registry 完整性与原生表示对应仍为未完边界。

*不可变 checkpoint／片段缓存扩展。* CheckpointCache 对实际 source_continuation 请求证明片段观察重放、源 CPS 交接、VC 保持和有条件安全；发布子 checkpoint 保持父项，淘汰祖先保持完整保存的子 continuation。入口状态、fresh 或 ledger 不同拒绝匹配，完整 frontier 的逐项对应不丢 alternatives。原生受控序列通过 COW 保留真实入口／出口与历史，显式 from_query 防止不同入口混用片段结果；缓存命中不重新执行该区间，但仍不验证旧义务。13 项局部结论已编译通过，全量审计另行登记；不能用此前 996 模块结果代替。OS COW、进程／fd／solver／pending 与源 CPS 的整体对应及同源局部修改重算仍未完成。

该 checkpoint 扩展的统一审计现已通过：997 个模块、4615 项闭合假设检查、零全局公理项，独立 coqchk 成功，1002 项输入哈希一致。全部已检查源码和原始日志归档于 `records/program-point-20261103/checkpoint-fragment-cache-20261103/full-coq-audit/`。这不解除上述 OS／原生表示与同源修改重算边界。

*局部 updater 转换缓存。* UpdaterTransitionMemo 直接使用 WriteCPS 的 before／write_event／after 语义值。既有 updater soundness 对 code 参数全称量化，因此完全相同的局部语义转换可复用已计算 NL，即使 oracle 元数据标识不同；不把源码摘要等同于这些语义值。命中匹配前提必须给出实际状态／事件相等，未命中执行当前 updater；符号堆、H?、pure/local 与原 VC 均保持。原生仍重新执行 C，仅在显式 static-context-transition 接口下缓存 NL patch，并永远重算 pending 决策。当前只投影解析器确定的简单十进制 RHS／return 字面值的提示上下文，保留所有声明、规约及当前真实事件。投影充分性、NL 含义跨版本不变、完整 adapter 输入与原生表示仍须对应；不能据此宣称一般局部代码修改的 continuation 已完成。七项新结论已局部编译；独立内核与扩展后的统一审计结果在该轮 records 单独登记，不能沿用 997 模块快照冒充新审计。


*原生分支调度扩展。* `NativeBranchScheduling.v` 直接证明 fork 后两侧独立入口 ledger 的真／假路径安全，沿用原 combine 并要求汇集全部 worker VC 有效；不误用串行 ledger 传递来假设任意 continuation 对日志不敏感。调度置换保留源 CPS continuation 的全部结果、每个 worker 及其入口 VC，进一步由既有源执行 soundness 得到逐任务安全。共享 fresh 步骤满足本地／全局下界且连续分配严格递增。十项结论局部编译与独立 coqchk 已通过；新聚合范围为 999 模块／4632 项假设检查，完整审计尚待运行，不能沿用 998 或更早快照结果。原生 COW 栈、AST 槽枚举、OFD、pending 注册表、原子操作与表示对应，分支与缓存续算组合及固定模型性能／质量仍未完成。
