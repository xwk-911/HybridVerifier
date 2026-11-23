= 最终定理的可信接口（2026-11-01，R8 更新）

权威类型为 HybridQCPWholeSourceSoundness.v 中的 hybrid_qcp_source_cps_soundness；最终类型／假设及实际检查器打印记录在 records/final-source-proof-20261031/。没有全局核心公理依赖，但定理的下列显式前提仍必须满足。

+ canonical 与实际 symcheck 满足 symcheck_sound；最终 checker 接受的每个冻结 VC 对其所有具体模型有效。LLM 的布尔 supported 回答本身不构成这个保证。
+ NL interpretation 满足局部性，NL demand 证书正确描述其依赖地址。precision policy 只对实际启用的 precise 匹配提供认证，不要求所有谓词 precise。
+ 写入、调用、声明和离开的 updater 在真实具体后状态建立其输出 NL，且输出／选择器／region plan 符合普通变量界。改写资源来源和循环资源不是外部 oracle，由实际冻结 VC 导出。
+ 仅对无内部代码的已声明外部过程，要求同一 supported Require 足迹上的局部部分契约、有限实际前缀安全和实际返回保持有限内存；从契约 Fresh 导出分配元数据的外部路径，另要求实际返回满足 nullable_fresh_contract：空值不提供分配事实；非空分支满足正宽度、新区域及旧分配域保持。没有独立函数名注册。外部过程不必终止。
+ 初始具体世界有限；实际签名／参数数量、程序与契约的 source 自由变量界以及参数局部类型是普通良构条件。一次 canonical 声明检查对应所有实际参数和同一真实分配／清理地址，已由 Coq 证明。

内部返回契约、内部 allocator 保证、内部 callee safety、递归 entry certificate、所有内部返回有限性、循环 effects／trace_scoped_heap 及声明 source_exposure_coverage 均在证明链内推导；不能重新把这些列为最终环境接口。最终定理没有调用终止、空 retained、无指针写、所有谓词 precise、所有堆 storage-only 或 source Sym 被删除的限制。

Coq 模型是明确的 typed、non-overlapping logical slots 及全函数算术。最终定理证明修正后的抽象源 CPS 检查器；不等于 C 字节布局、完整 UB、C／Python 实现、VC 编码器或真实 LLM 的 refinement。修正规则已并入 hybrid-qcp-semantics.typ 主体；原规则见 records/original-semantics-20261031.typ，修改前文档和位置对应保存在 records/formal-sync-20261101/。
