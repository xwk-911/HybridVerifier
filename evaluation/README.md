# HybridVerifier Evaluation

用于评估混合规约验证器的三项核心研究问题（详见 `/home/kevinx/sac-c-parser-cloud/eval-plan.md`）：

- **RQ1（规约缺陷定位）**：`configs/rq1_localize.json` + `rq1_runner.py`
- **RQ2（端到端 Verdict 并行验证）**：`configs/verdict_formal.json` vs `configs/verdict_hybrid.json` + `verdict_runner.py`
- **RQ3（HoarePrompt 消融）**：`configs/verdict_hoareprompt.json` 及 RQ1 的 `hoareprompt` 分支

默认模型配置均为 **`codex-personal` / `gpt-6.2-sol`（GPT-6.2 Sol, reasoning=high）**，可在 `configs/*.json` 中统一修改。

## 目录结构

- `configs/`：独立实验参数配置（模型、并发槽位 $N$、超时、容器配额、updater 参数）
- `prompts/`：独立启动提示词（`verdict_worker.md`、`align_hybrid.md`、`align_hoareprompt.md`、`rq1_hybrid.md`、`rq1_hoareprompt.md`）
- `skills/`：轻量专用 Skill（`hybrid-align/SKILL.md`、`hoareprompt-align/SKILL.md`）
- `runtime/`：Docker 隔离运行时（`Experiment.Dockerfile`、`run_container.py`、`verification_client.py`）
- `manifests/`：样本与真值清单模板（复制 `*.example.json` 为 `rq1_cases.json` / `verdict_cases.json` 后填入具体案例）
- `dataset/`：清理后的初始任务输入（不含参考证明）
- `runs/`、`checks/`、`results/`、`controller/`：运行产物，默认已被 `.gitignore` 忽略

## 快速检查（不启动真实实验）

```bash
cd /home/kevinx/sac-c-parser-cloud/HybridVerifier

# 校验 RQ1 与三套 Verdict 配置、Prompt、Skill 与 Docker 隔离命令
python3 evaluation/rq1_runner.py --config evaluation/configs/rq1_localize.json --dry-run
python3 evaluation/verdict_runner.py --config evaluation/configs/verdict_formal.json --dry-run
python3 evaluation/verdict_runner.py --config evaluation/configs/verdict_hybrid.json --dry-run
python3 evaluation/verdict_runner.py --config evaluation/configs/verdict_hoareprompt.json --dry-run
```

## 构建隔离镜像（需要运行实验时）

```bash
cd /home/kevinx/sac-c-parser-cloud/HybridVerifier
docker build -f evaluation/runtime/Experiment.Dockerfile -t hybridverifier-eval:latest .
```
