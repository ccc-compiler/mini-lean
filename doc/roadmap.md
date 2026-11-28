# 已知限制與後續工作

本文件列出 `mini-lean` 目前**沒有**實作的東西，以及若要把它推成真正的
mathlib 級系統，需要依序補上什麼。

## 目前的限制

### 型別系統

| 缺什麼 | 影響 |
| --- | --- |
| 使用者定義的歸納型別與 recursor | 無法定義 `List`、`Polynomial`（內建多項式）、`Subtype`、`Sigma` 等；`structure` 只能做「公理化的記錄」，且欄位不可依賴先前欄位 |
| 隱含參數 / 推論變數 | 每個引理都要手寫所有參數；`Pair.fst α β p` 這類呼叫冗長 |
| typeclass / instance 搜尋 | 代數階層（group / ring / field）無法模組化；只能用 `section` 變數硬寫 |
| quotient type | 無法用商建構 `Int`、`Rat`、`Real`（Cauchy 序列取商）、多項式環 |
| 宇宙多態 | 只能用固定 `Type` / `Type n` |
| `Prop` 上的 proof irrelevance、function extensionality、quotient soundness | 只能以公理形式另外宣告 |
| heterogeneous equality（`HEq`） | 只能處理同型等式 |

### 邏輯與 tactic

| 缺什麼 | 影響 |
| --- | --- |
| `apply` / `have` / `calc` / `induction` / `cases` / `simp` | 證明只能靠 `exact`、`rw`、`rfl`、`assumption` 拼出來 |
| `ring` / `linarith` / `field_simp` / `norm_num` | 多項式與不等式正規化要手寫 |
| `contradiction` / `by_contra` | 反證要手寫 `classical` 與 `Not` |

### 語法

* 沒有版面（layout）語意：命令以行末或關鍵字結尾，縮排不影響解析。
* `let` 必須寫成 `let x := e; body`。
* `structure` 的欄位以 `{ … }` 括住並用逗號分隔。
* `+ - * / ^` 固定為 `Nat` 運算，沒有 overloaded notation。

### 分析

* `Real`、`Complex`、`deriv`、`integral` 皆是公理，沒有從零建構的實數／複數。
* 沒有極限、連續、緊緻性、測度論。

## 後續工作（建議順序）

1. **歸納型別 + recursor**
   這是最關鍵的一步：讓 `List`、`Fin`、`Sigma`、`Or`/`And`/`Exists` 變成真正
   的歸納型別，`structure` 也能升級成有計算規則的 record（於是依賴欄位可用）。
   需要：kernel 支援歸納型別的項與值、recursor 的生成、陽性檢查、模式比對與
   終止性檢查。
2. **隱含參數 + typeclass**
   有了隱含參數，`structure` 就能像 Lean 一樣把運算與律打包，取代目前到處
   手寫 `add` / `mul` 的 section 變數。
3. **quotient type**
   用來建構 `Int`、`Rat`、`Real`（Cauchy 序列）、多項式環，並支援
   quotient soundness。
4. **戰術擴充**：`apply`、`have`、`calc`、`induction`、`cases`、`simp`、
   `ring`、`linarith`。
5. **從零建構分析**：極限與連續、`Real` 的完备性、導數、Riemann 積分，然後
   `examples/ftc.lean` 中的 `FTC_part1` 與 `deriv_sub_eq_zero_constant` 就能
   從公理降級為定理。
6. **從零建構複分析**：整函數、Cauchy 積分定理、Liouville 定理，然後
   `examples/fta.lean` 中的 `liouville` 與 `poly_inv_*` 也能降級為定理。
7. **效能**：快取正規化結果、`opaque` 宣告、heartbeat 限制、平行化。

## 目前的「誠實聲明」

在 `examples/ftc.lean` 與 `examples/fta.lean` 中，被假設的部分正是分析裡最
困難的部分。要把這兩個檔案升級為「從公理基礎推出」，需要第 5、6 步的工作；
在那之前，這兩個檔案示範的是**推理結構**（proof architecture）而不是
從零建構的分析學。
