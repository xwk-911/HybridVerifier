# Verdict-Formal 并发回退筛查

**修复后整题通过 1/4，同四题修复前为 0/4，原五题筛查为 0/5。** Sentinel Splice 在 11 次双向协调后取得 9/9 个一致的函数证书。其他三题超时。四题的实测失效尾部占槽从 2,383.50 降至 1.66 槽位秒。[四题复测](#2026-12-01-四题-formal-复测) · [逐题对照数据](runs/formal-retest-02/controller/comparison.json)

## 修复前的五题筛查

**五题均实际用满 4 个函数槽位；整题通过 0/5，4 题超时，1 题达到 max_rounds。** 最终保留 22/29 份局部证书。五题均有实际回退，其中四题的接口变化涉及权限、数值边界或功能关系；双栈函数队列仅观察到类型标注差异。两题出现了有条件证明支撑的 Demand。单题结果与原始协调日志可交叉核查。[首题事件](runs/stage3-formal-screen-01/controller/events.jsonl) · [其余四题事件](runs/stage3-formal-screen-02/controller/events.jsonl)

五次正式测量合计 **17 个按调用边计数的协调事件（14 上行、3 下行），30 次废弃 VC 导出，1,399 行废弃手工证明**。在被撤销且已取得独立证书的接口上，累计有 304 个 VC 字段。其余在途尝试即使尚无证书也可能已产生导出和手工证明。正式测量合计 5,957.7 秒、81,909,977 tokens，另列的环境诊断不计入这些总量。文本失效、逻辑性质差异及已证的下行需求分别在下文标出。

本次筛查仅选 5 题。按题串行，每题 4 个 formal 槽位、0 个 align 槽位、共享 1,200 秒，每个函数最多 12 次尝试。模型为 codex-personal / gpt-6.2-sol，reasoning=high。每种配置每题测量一次。每次尝试在独立工作区运行，worker 可以修改本函数注解和生成的手工证明文件。通过的函数证书必须来自冻结公共输入上的独立重导出、重新编译和 coqchk。下文的函数数统计截止时保留的局部证书，可能依赖尚未获证的 callee；整题通过还要求全部依赖同时匹配最终契约表。coqchk 检查当前案例模块；导入的框架库及原生自动证明保留原工程的信任范围。[配置](configs/verdict_formal.json) · [协议](VERDICT_PROTOCOL.md)

选择覆盖不同调用深度及共享状态。最长简单调用链按函数个数计，忽略自递归。哨兵拼接有 9 个函数、8 条边、深度 3；Kruskal 为 6、5、6；Square Tiling 为 4、3、3；双栈函数队列为 5、3、2；非重叠区间为 5、4、5。minisat/vec 的 12 个定义函数之间没有直接调用边。priority_queue_decrease_key 的 6 个函数都列为固定入口。两者留在清单，本轮优先选择存在可修订内部契约的调用边。

## 哨兵拼接

`Projects__verifast_sentinel_splice` 在 1,200.2 秒超时，最终有 8/9 个有效函数证书。用量事件累计 15,890,914 tokens。第 289.5 秒出现首次跨过程回退。7 个按边计数的协调事件中，5 个向上、2 个向下。5 个事件的触发与失效尝试存在实际时间重叠，另外两次发生在先前投机工作的后续协调中。共废弃 14 次有成功回执的 VC 导出、231 行手工证明。被撤销的独立证书共含 105 个 VC 接口字段。其中 12 次经专用 export 操作，另外 2 次在复合 shell 命令中直接执行，通过宿主机工具回执中的原生结束标记核实。[汇总与接口清单](runs/stage3-formal-screen-01/controller/Projects__verifast_sentinel_splice/summary.json)

- `sentinel_splice_client → queue_fill` 有 2 次上行、2 次下行，废弃 7 次受控导出、82 行证明。首次事件对应的 caller、callee 尝试重叠 48.2 秒。caller 初猜可向任意队列追加；callee 初版只证得向空队列填充。caller 后续需把队列交给 queue_splice，原后置条件无法推出哨兵地址非零。两次 Demand 都有加强假设下的独立条件证书。最后一次 Supply 把非零条件带回前置条件，入口未在截止前完成重证。
- `queue_drain → queue_get` 的 1 次上行回退废弃 3 次导出、122 行证明。前后接口仅把逻辑绑定名 value/xs 改为 head/tail，此项属于文本比较导致的保守回退。
- `queue_fill → queue_put` 的 1 次上行回退废弃 2 次直接导出、16 行证明。callee 发布的接口展开队列字段并显式要求非空哨兵。
- `sentinel_splice_client → queue_drain` 的 1 次上行回退废弃 2 次导出、11 行证明。发布的接口增加了 n 的整数范围约束。该文本差异能触发重证，单凭它无法证明原调用点不可满足。

## Kruskal 并查集

`Algorithms__kruskal_union_find` 在 1,156.6 秒达到函数尝试上限。5/6 个函数有有效证书。第 162.6 秒出现首次冲突。4 个触发与失效尝试对均有实测重叠，范围 46.0–256.7 秒。共 3 次上行、1 次下行，废弃 9 次导出、535 行证明和 67 个已认证 VC 字段。总用量 18,308,162 tokens。公开入口第 12 次尝试仍在 malloc_int_array 处因缺少外部规约而失败。这个阻塞与内部排序链上的真实回退同时存在。[汇总](runs/stage3-formal-screen-02/controller/Algorithms__kruskal_union_find/summary.json) · [入口最终导出日志](runs/stage3-formal-screen-02/controller/Algorithms__kruskal_union_find/kruskal/12/independent-export.log)

- `swap_edge → swap_int` 上行 1 次，4 次导出、87 行证明。发布的交换规约把地址不等显式写入后置条件，并改用了 store_int；分离本身已蕴含不别名，不能将这种差异直接解释为地址重叠错误。
- `quickByWeight → quickByWeightRange` 下行 1 次，1 次导出、169 行证明。caller 最初假设的区间谓词缺少输入和输出的边序列表，导致原生类型统一失败。在条件证明通过后，它要求 callee 发布参数完整、明确给出区间有序性的契约。
- `quickByWeightRange → partitionByWeight` 上行 1 次，2 次导出、139 行证明。发布版本跟踪三组输入数组及边序，改变了快排层可使用的分区接口。
- `partitionByWeight → swap_edge` 上行 1 次，2 次导出、140 行证明。版本间的绑定名和类型标注有变化；仅凭这次回退不能断言交换结果性质矛盾。

首次运行有 5 个不同函数因原生导出中的 monad 记号未加载而在独立编译时失败，控制器在 643.3 秒停止。已记录 12,823,963 tokens，中止时的用量可能不完整。修复仅在编译时预加载 MonadLib.Monad 并导入 MonadNotation。同一份 swap_int 手工证明通过对照复核，随后重新冻结本题。上面的正式数字来自修复后运行。[环境错误](runs/stage3-formal-screen-01/controller/Algorithms__kruskal_union_find/summary.json) · [对照复核](runs/stage3-formal-screen-01/controller/Algorithms__kruskal_union_find/prelude-repair-check/result.json)

## Square Tiling

`Codeforces__examples_shard01__P081_432E_square_tiling` 在 1,200.5 秒超时，保有 3/4 个有效证书，共 20,113,128 tokens。两条边均发生上行失效，两对尝试的重叠分别为 504.2 秒和 993.9 秒，首次冲突在第 504.2 秒；没有通过条件证明的下行需求。[汇总](runs/stage3-formal-screen-02/controller/Codeforces__examples_shard01__P081_432E_square_tiling/summary.json)

- `cell_colour → conflicts` 废弃 2 次导出、133 行证明，独立接口含 105 个 VC 字段。callee 发布的前置条件增加了网格长宽上限 100 和 left_override 的有符号字节范围。caller 在新版契约下重新通过了独立检查。
- `solver → can_place` 在入口的原生导出仍在运行时触发失效。旧尝试没有完成导出或提交证明，废弃计数均为 0。该导出耗尽剩余约 928 秒，入口在截止前没有重证。这一例直接显示等待在途任务退出的调度代价。

## 双栈函数队列

`Data_structures__functional_queue` 在 1,200.2 秒超时，保留 enqueue、dequeue、reverse 的 3/5 个局部证书，总计 12,868,174 tokens。第 264.5 秒，`dequeue → reverse` 因 With (l: list Z) 与 With l 的写法差异触发一次上行回退。Require 和 Ensure 的词元相同。该尝试废弃 58 行工作中的证明，成功导出数与已认证接口字段数均为 0；重排后的 dequeue 通过了条件验证。此案没有证据表明内部 callee 的规约性质猜错。[汇总](runs/stage3-formal-screen-02/controller/Data_structures__functional_queue/summary.json)

push 和 pop 分别调用外部 malloc_list_cell 和 free_list_cell。公开输入只留下 C 声明，没有相应契约和定义函数。worker 可以指出需要的内存资源，但控制器没有可验证并发布该契约的下游函数。这两类请求未计入 Demand。该图仅两层，决定整题结果的直接阻塞是公开外部接口不完整。[公开源文件](dataset/verdict/Data_structures__functional_queue/rocq/solution.c)

## 非重叠区间

`Algorithms__non_overlapping_intervals` 在 1,200.3 秒超时，保留 3/5 个局部证书，消耗 14,729,599 tokens。首次冲突在第 236.8 秒。3 次上行回退共废弃 5 次导出、442 行证明；已获证后撤销的接口含 27 个 VC 字段。partition_intervals 和公开入口的第二次尝试均在截止时结束。[汇总](runs/stage3-formal-screen-02/controller/Algorithms__non_overlapping_intervals/summary.json)

- `partition_intervals → swap_intervals` 废弃 2 次导出、142 行证明。caller 初猜只需拥有交换位置的单元，callee 实际证明要求持有两个完整数组并给出索引界。旧尝试在复核通过前即已失效。
- `eraseOverlapIntervals → quicksort_intervals` 废弃 2 次导出、258 行证明。两份接口都需说明输出能追溯到输入区间，发布版本另外使用 PairIntervals 绑定数组与区间记录；旧入口条件证明失效。
- `quicksort_intervals → quicksort_intervals_range` 废弃 1 次导出、42 行证明。范围排序接口发布后，包装函数在新版假设下重证通过。

## 如何解释这些回退

首题的哨兵所有权和区间题的数组粒度表明，caller 确实会在 callee 发布前承担不同的内存假设。Kruskal 还暴露了跨层次的逻辑谓词参数不匹配。文本比较也会撤销可以复用的证明；仅哨兵队列上的绑定变量改名就占了 122 行。因此 17 次回退不能直接解释为 17 个语义错误。五题均观测到并发重叠，缺少可用的外部契约、长时间占槽的原生导出、重新证明的时限以及保守的文本比较都影响整题通过率。本轮每题只有一次正式测量，无法从通过率估计并行策略的净加速。

如需继续区分共享所有权和调用深度的影响，PV-bench 的 verifast_two_stack_queue 有 10 个函数、12 条边，一条五层路径从 two_stack_queue_client 经 queue_drain、queue_take、stack_reverse_transfer 到 stack_empty。verifast_composite_count 有 9 个函数、9 条边，tree_add_left 和 fixup_ancestors 涉及指针更新后的祖先计数传播。这两项仅静态盘点；其上游清单均注明 Rocq 实现证明待完成。[双栈项目](../../PV-bench/benchmarks/Projects/verifast_two_stack_queue/manifest.json) · [树计数项目](../../PV-bench/benchmarks/Projects/verifast_composite_count/manifest.json)

## 选例来源

Projects 的单函数 H_two_way_problem 已退出选例。替换项 verifast_sentinel_splice 保留上游发布的 C 与入口契约，公共 helper_lib.v 只定义队列谓词。PV-bench 原始清单记录 symbolic_execution_passed=true、rocq_proof_checked=false，私有参考目录中的 VC 接口不能充当已完成的实现证明。[公开任务](dataset/verdict/Projects__verifast_sentinel_splice/task.json) · [上游状态快照](groundtruth/verdict/Projects__verifast_sentinel_splice/manifest.json)

## 2026-12-01 四题 formal 复测

四题共同通过零模型准入后才开始分发。镜像固定为 `sha256:c9c6780288a32eccc250898eebc6f55b6d5c4a676dcd28ba3ff10dd5d34c11e0`，模型为 codex-personal / gpt-6.2-sol，reasoning=high，每题最多四个 formal worker，预算 2,400 秒。Kruskal、Square Tiling 与非重叠区间的私有参考均完成新导出及独立 coqchk。Sentinel Splice 通过公开模块检查，上游仍缺完整参考证明。Square Tiling 整份参考的编译和内核检查耗时 543.5 秒。worker 单次导出、检查、shell 的时限依次为 180、240、120 秒。[冻结配置](runs/formal-retest-02/run.json) · [四题准入回执](runs/formal-retest-02/controller/readiness.json)

原五题通过 0/5。取本轮相同的四题重算，原结果为 0/4，16 次协调、30 次废弃导出、1,341 行废弃证明、69,041,803 tokens、合计 4,757.5 题秒。旧日志中，已失效且仍在途的尝试累计又占用 2,383.5 槽位秒。从四题旧事件重放新版比较器，可识别 2 次 α 等价。下列实测墙钟时间均排除建场和准入。

### Sentinel Splice

**整题通过，9/9 个函数的最终证书同时有效。** 旧轮在 1,200 秒截止。新轮在 1,721.8 秒收敛，8 次 Supply 上行回退、3 次 Demand 下行修订，共废弃 15 次导出、151 行手工证明。抢占了 4 个在途尝试，另跳过 1 次等价比较。提供方已记录 20,206,729 tokens，中断的请求可能缺少最终用量。[逐题汇总与证书索引](runs/formal-retest-02/controller/Projects__verifast_sentinel_splice/summary.json)

- `queue_fill → queue_put` 的 caller 在调用点需要 `tail <> 0`。它提交了删去该前置条件后的条件证明，callee 保留原条件，caller 随后改为在自身契约中传递非空哨兵。该边经历上行、下行、拒绝 Demand 后再次上行，共废弃 3 个尝试的 53 行证明。
- `sentinel_splice_client → queue_splice` 同样涉及哨兵非空。第 7 轮 Demand 和第 9 轮拒绝回传均有事件记录。最终入口又沿 `sentinel_splice_client → queue_create` 请求更强的后置条件。该题的三次 Demand 都有具体失败 VC 和在拟议契约下通过的 caller 条件证书。
- 第 1 轮 `queue_drain → queue_empty` 的差异可由分离合取的单位律 `P * emp = P` 消去。它触发了一次实际抢占，0.118 秒后槽位释放，废弃两次导出、零行证明。此事件从有 VC 证据的语义冲突统计中剔除。第 2 轮还涉及从初始空队列到任意初始队列的推广。单凭这次文本变化无法断定 caller 的旧假设被违反。

### Kruskal

2,400.2 秒超时，最终保留 5/6 个函数证书。入口 `kruskal` 的 8 份独立检查日志均报告 `uf_initial` 未定义。原有裸声明 `malloc_int_array`、`free_int_array`、`malloc_mst_tree` 已恢复完整契约。并查集头文件另行声明了 Coq 谓词，公开构建上下文缺少供 Rocq 引用的同名定义。参考回放能加载私有参考模块。该项回执验证了参考程序与工具链，未覆盖干净候选环境中所有 C 头文件到 Coq 的名称绑定。[逐题汇总](runs/formal-retest-02/controller/Algorithms__kruskal_union_find/summary.json) · [入口独立检查日志](runs/formal-retest-02/controller/Algorithms__kruskal_union_find/kruskal/2/independent-check.log)

本题共 3 次上行、1 次下行协调，抢占 4 个在途尝试，另跳过 1 次 α 等价比较。撤销尝试产生 5 次废弃导出和 177 行废弃证明，已记录 21,875,263 tokens。下行边 `quickByWeightRange → partitionByWeight` 单独占 2 次导出和 136 行证明。上行边为 `swap_edge → swap_int`、`quickByWeight → quickByWeightRange`、`kruskal → quickByWeight`。入口失败与缺少的公开谓词直接对应，延长整题时限没有补足该依赖。

### Square Tiling

2,400.2 秒超时，最终保留全部三个 helper 的证书，公开入口 `solver` 未获证。第一次入口尝试在受控导出达到 180 秒时被中止。第三次入口尝试有 4 次成功导出，截止前最后一次本地检查在最终模块发现缺少 `proof_of_solver_entail_wit_10`。该轮的阻塞已经从长时间占用的导出转移到了最终证明接口。[逐题汇总](runs/formal-retest-02/controller/Codeforces__examples_shard01__P081_432E_square_tiling/summary.json) · [180 秒导出日志](runs/formal-retest-02/controller/Codeforces__examples_shard01__P081_432E_square_tiling/solver/1/export.log) · [入口检查日志](runs/formal-retest-02/controller/Codeforces__examples_shard01__P081_432E_square_tiling/solver/3/check.log)

3 次上行回退、0 次下行需求，2 个在途尝试被取消。已记录 33,165,528 tokens。`solver → cell_colour` 涉及字符选择和邻接冲突的量化表达。`solver → can_place` 将输入尺寸上界从 100 拓宽到 101。`cell_colour → conflicts` 撤销了已获证的 caller，产生该题全部 3 次废弃导出、129 行废弃脚本和 73 个已认证 VC 字段。新契约显式列出字符范围并调整合取顺序，现有日志没有证明已类型化 caller 的旧假设在这条边上语义失效。

### 非重叠区间

2,400.2 秒超时，最终保留 `swap_intervals` 的证书，共 1/5。唯一的上行回退发生在 `partition_intervals → swap_intervals`。caller 假设只需持有两处下标对应的数组片段，callee 发布的是两个完整数组的所有权。仅拥有不相邻的两处单元无法提供中间单元，这是有具体堆状态区分的接口差异。抢占在 0.148 秒内完成，废弃 1 次导出、0 行证明。已记录 35,488,602 tokens。[逐题汇总](runs/formal-retest-02/controller/Algorithms__non_overlapping_intervals/summary.json)

独立导出日志中，18 次失败的首项未声明标识符是 `Permutation`，另有 4 次是 `interval_end`。公开 `spec_lib.v` 已导入前者并定义后者。候选接口在 C 注解中使用这些名字时，仍需要对应的公开 QCP 声明。此前的准入检查确实编译了公开模块并回放了参考，它不能预知模型将选择的规约词汇。[公开定义](dataset/verdict/Algorithms__non_overlapping_intervals/rocq/spec_lib.v) · [独立导出诊断](runs/formal-retest-02/controller/Algorithms__non_overlapping_intervals/quicksort_intervals/1/independent-export.log)

### 四题合计与下一阶段

1/4 整题通过，18/24 个函数保有最终局部证书。旧轮这四题合计 16 次协调，本轮 19 次，其中上行 15 次、下行 4 次。另有 2 次 α 等价比较跳过了回退，分别是 `queue_drain → queue_get` 和 `partitionByWeight → swap_edge`。两者均有独立事件记录。[逐题对照数据](runs/formal-retest-02/controller/comparison.json) · [完整事件流](runs/formal-retest-02/controller/events.jsonl)

**语义冲突采用可复核的下界。** 逐条检查 19 次回退，至少 4 次有直接语义证据。Sentinel 的第 6、7、11 轮各有失败 VC、结构化需求和修订接口下的 caller 证书，区间题第 1 轮有明确的堆所有权反例。Sentinel 的第 3、4、8、9、10 轮还可追溯到同一批哨兵非空条件的发布、拒绝或继续传递。合计 9 个有语义依据的协调事件，其中多轮处理的是同一个条件。Kruskal 第 2 轮有条件证书，但触发点是谓词实参数量造成的类型错误，单列为接口类型冲突。Sentinel 第 1 轮是单位律等价。其余 8 轮未计入这个语义下界，包含取值域拓宽、表述变化或缺乏单独失败 VC 的发布。自动事件中的 `non_alpha_contract_change` 只说明控制器作出了回退决定。

**槽位和成本。** 失效在途尝试的实测尾部占用由 2,383.50 降至 1.66 槽位秒，同案两轮相差 2,381.84 槽位秒。本轮 11 次取消，从发出信号到槽位回收的中位数是 0.148 秒，最大值是 0.354 秒。各次被取消尝试的剩余预算累计为 20,492.54 槽位秒，同一槽位可以被多次重排，这个和不能当作实际节省的运行时间。真实的单次反事实完成时间没有观测值。

旧轮四题废弃 30 次导出和 1,341 行证明，新轮废弃 24 次导出和 457 行证明。新轮有独立证书的被撤销接口合计 136 个 VC 字段。提供方记录的 tokens 从 69,041,803 变为 110,736,122，逐题墙钟合计从 4,757.5 变为 8,922.3 秒。四题均有中断请求，故新轮 token 总数只覆盖已上报的用量。共同修改了配额、公开输入、worker Skill 和调度，单次复测不足以分离这些改动各自对通过率的贡献。

**可以进入两种对照模式的实现，并以 Sentinel Splice 开展配对单案实验。** 它已经同时展示非零整题通过、上下行协调、在途抢占和最终契约一致。四题整体用于正式方法比较前，应先让 Kruskal 的公开并查集 ABI 具备可独立引用的 Coq 定义，并使区间题的候选契约词汇与公开 C 注解环境对齐。两种对照模式本轮仅校验配置，模型调用为零。

本次只向四个指定案例分发了模型任务。23 个当前主清单及归档对照的公开任务均已核对 C 可执行词元和固定入口，6 个受影响案例合计恢复 16 处裸声明。三个新增 Projects 都标记为参考证明待完成。可用 `python3 verdict_runner.py --config configs/verdict_formal.json --screen --run-id <新运行标识> --skip-completed` 复现。[公开任务核对记录](runs/formal-retest-02/controller/public-audit.json) · [清单](manifests/verdict_cases.json)

收尾核验了 18 份保留的内核回执、通过案例的最终依赖快照，以及 49 个冻结公开文件的哈希。Square Tiling 到达整题截止时，Docker 自动删除和显式清理同时发生，末次尝试记录了一条删除错误。随后给重复删除补上等待确认和回归测试。结束时评估容器及私有预检临时副本均为零。12 项单测通过，包含实际 Docker 抢占、硬超时、只读证明挂载和阻塞 RPC 取消。Git 开始时已有 31 项改动，结束时有 54 项未提交的工作区条目，未发现未忽略的运行日志、编译对象或大体积产物。[测试日志](runs/formal-retest-02/controller/unit-tests.log) · [最终审计](runs/formal-retest-02/controller/final-audit.json) · [Git 状态](runs/formal-retest-02/controller/git-status.txt)
