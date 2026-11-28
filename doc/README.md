# mini-lean 文件

`mini-lean` 是一個用 Rust 寫的迷你 Lean 相依型別證明引擎。它有真正的
kernel（以 NbE 做定型與正規化），而不是玩具直譯器。

| 文件 | 內容 |
| --- | --- |
| [language.md](language.md) | 語言參考：命令、項、tactic、section、structure、prelude |
| [engine.md](engine.md) | 引擎架構：term/value、conv、NbE、elaborator、driver |
| [tutorial.md](tutorial.md) | 教學：從最小例子到群論、環論、記錄 |
| [theorems.md](theorems.md) | 畢氏定理、微積分基本定理、代數基本定理的開發說明 |
| [roadmap.md](roadmap.md) | 已知限制與後續工作（歸納型別、typeclass、quotient、從零建構的實分析） |

## 快速上手

```sh
cargo run --release -- examples/basics.lean   # 執行範例
cargo test                                   # 執行測試
cargo build --release && ./target/release/mini-lean examples/ftc.lean
```

指令列介面只有一個參數：

```text
mini-lean <file.lean>
```

每個 `#eval` / `#check` 各輸出一行；錯誤以
`file:line:col: error: message` 的形式寫到 stderr，離開碼為 1。
