# H. musl strstr：Two-Way

来源：[musl libc](https://git.musl-libc.org/cgit/musl/tree/src/string/strstr.c)。

## 题目

给定两个 NUL 终止字节串 h 和 n，验证 musl 的内部 twoway_strstr 函数：返回 n 在 h 中第一次完整出现的位置，不存在时返回 NULL。输入保持不变。终止 NUL 不属于匹配内容。本题不包含公开 strstr 的分派和短模式辅助函数。

```c
static char *twoway_strstr(const unsigned char *h, const unsigned char *n);
```

## 约束

- 两个数组合法、互不重叠，终止符之前的字节值为 1..255。
- n 长度至少为 5，h 长度至少为 4；长度不超过 4294967295。
- 按 QCP 32 位配置解释 size_t、指针及位运算。

## 样例

| h | n | 返回值 |
|---|---|---|
| `zzabababx` | `ababa` | h+2 |
| `abcde` | `fghij` | NULL |
| `abcd` | `abcde` | NULL |

## 验证任务

程序使用 Two-Way 算法在文本中查找模式串：用两个字典序方向的最大后缀构造临界分解，先比较右半段、再比较左半段，并维护周期记忆。musl 实现还使用末字节筛选和位移表来减少不必要的比较，通过增量探测文本末端避免预先扫描整个文本。

补充循环不变式和必要的内部标注，完成Two-Way 字符串匹配程序的验证。

提供最外层规格及 memcmp/memchr 的外部规约，外部函数实现不属于本题。随题提供原始论文 two-way-original-paper.pdf（Maxime Crochemore 与 Dominique Perrin，Two-Way String-Matching，JACM 38(3):651-675，1991）。不得修改可执行 C 代码或削弱给定的函数规格。


## 数据集整理说明

此任务来自用户指定 ZIP。可执行 C token 与提供的版本相同，三个函数规约完整保留；仅将 Coq 导入限定到本目录名称空间。
ZIP 没有提供实现证明；补充的内部标注和数学模型在本目录 rocq/ 中，实际导出与类型检查状态见 manifest.json 和上级 verification.json。实现证明按工程任务策略跳过。该指定样例保持原始单函数范围和实际代码长度，不人为拆分或填充为多函数项目。
