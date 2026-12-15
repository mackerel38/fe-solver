# 手法の一覧

このソルバが使う手法を、検証核の規則・解の表現・探索の手法・足りない手法の系統に分けてまとめる。
手法を加えたり変えたりしたら、この一覧を更新する。各手法には「効く方程式の類」と「対応するテスト」を書く。

- 検証核: `crates/kernel`（事実を作れるのはここの規則だけ）
- 探索: `crates/solver/src/search/`（どの規則をどの順で呼ぶかを決める）、`engine.rs`（証明つきの書き換え）。
  手法ごとのファイル: `mod.rs`（探索の流れ）、`substitution.rs`（3.1 代入）、`elimination.rs`（3.2 消去・因数分解）、
  `splits.rs`（3.3 場合分け）、`lemmas.rs`（単射性・零点の補題）、`properties.rs`（3.4 性質・既知の型）、
  `reduction.rs`（3.5 帰着）、`finalize.rs`（3.6 解の形の確定）、`shift.rs`（3.8 対称性・値の補題・平行移動型）、
  `util.rs`（共通の補助関数）
- テスト: 規則ごと `crates/kernel/tests/rules.rs`、負のテスト `crates/solver/tests/negative.rs`、
  手法の汎用性（データベース外の方程式）`crates/solver/tests/tactics.rs`

## 1. 検証核の規則（事実を作る規則）

| 規則 | 内容 | テスト（rules.rs） |
|---|---|---|
| Axiom | 与えられた方程式 | axiom_is_the_equation |
| Instantiate | 全称の事実の変数に任意の式を代入する | instantiate_ok_and_errors |
| LinComb | 等式リテラルの多項式係数の一次結合（他のリテラルは選言として残る） | lincomb_ok_and_errors |
| Congruence | p = 0 なら f(u + m·p) = f(u)（他のリテラルは残る） | congruence_ok_and_errors |
| EqOrNe | p = 0 ∨ p ≠ 0（排中律のリテラル版） | eq_or_ne_rule |
| ZeroProduct / NonzeroFactor | 積が 0 なら因子のどれかが 0、0 でない因子で割る | zero_product_and_nonzero_factor |
| Resolve | 導出原理（L ∨ A と ¬L ∨ B から A ∨ B） | resolve_ok_and_errors |
| Trichotomy / StrictNe | 三分律、> 0 なら ≠ 0 | trichotomy_and_strict_ne |
| PosComb / MulIneq | 非負の結合、不等式の積 | pos_comb_rules, mul_ineq_rule |
| SquareRange | 変数が 2 乗でだけ現れる事実を t ≥ 0 の事実にする | square_range_rule |
| InvAxiom / Weaken | u = 0 ∨ u·inv(u) = 1、A から A ∨ B | inv_axiom_and_weaken |
| CauchyBounded | 加法的で片側に有界なら 1 次関数 | cauchy_bounded_rule |
| AffineXY | 既知の型 f(a·xy + g(x)) = a·x·f(y) + h(x)（g, h は y を含まない。x と y の役割が逆でもよい。前提は「x = 0 ∨ …」の x ≠ 0 でだけ成り立つ形でもよい）なら f(x) = (f(1) − f(0))x + f(0)（D35, D37） | affine_xy_rule |
| AffineFF | 既知の型 f(c·f(x)f(y) + g(x)) = d·y·f(x) + h(x)（c, d ≠ 0）なら f はアフィン（零関数でなければ全単射になり、逆関数で変数を取り替えると x ≠ 0 版の AffineXY に帰着。D37） | affine_ff_rule |
| AdditiveSquare | 「f(x² + y²) − f(x²) − f(y²) = 0」（0 以上で加法的）と「f(x²) − x·f(x) = 0」なら f(x) = f(1)·x（奇関数になり、全体で加法的、f(x + 1) との比較で 1 次。D39） | additive_square_rule |
| （解の族の検証）verify_solution / verify_piecewise / verify_additive(_kind) / verify_arbitrary | 事実は作らず、解の族の値（検証済みの印）だけを作る。詳細は 2 節 | 2 節の各テスト |
| ImportLemma | 別に解いた方程式（補題）の解の集合を取り込む | import_lemma_rule |
| 場合分け | 変数を共有しない選言の分割（SplitComponents）、排中律（SplitExcludedMiddle）、Merge、AbandonSplit | split_components_rejects_pointwise_disjunction, merge_rules, abandon_split_rule など |

## 2. 解の表現と検証

| 表現 | 検証 | 確定（葉を閉じる） | テスト |
|---|---|---|---|
| 多項式の族 f(x) = g(x; c…)（パラメータは独立な記号） | verify_solution（代入して恒等式） | mark_solution（∀x f(x) = g(x)） | verify_solution_rule |
| 区分的な族（区切り点、各区間で多項式） | verify_piecewise（x, y の符号と引数の区間で場合分け） | mark_piecewise（区間ごとの事実） | piecewise_verification, piecewise_marking |
| 加法的関数を含む族 f(x) = A(x) + g(x)（A は任意の加法的関数） | verify_additive（A を有理数係数の和で展開して恒等式） | mark_additive（f − g が加法的） | verify_additive_rule, mark_additive_rule |
| 条件つきの加法的な族（A(A(x)) = x の対合・A(A(x)) = A(x) の射影） | verify_additive_kind（A(A(u)) を u・A(u) に置き換えて展開） | mark_additive_constrained（加法性 + 条件） | additive_kinds_rule |
| 有理数と無理数で式を変える族 f(x) = g₁(x)（x ∈ ℚ）、g₂(x)（x ∉ ℚ）（g₁ ≠ g₂ は x の有理数係数の多項式）。病的な解の存在の証明（特殊解決）に使う | verify_rational_split（rational.rs。各変数が有理数か無理数かで分け、f の引数が有理数かを「有理数だけの式は有理数」「無理数 u と有理数 r, s で r·u + s は r ≠ 0 なら無理数・r = 0 なら有理数（r が定数でなければ 2 通りに分ける）」「判定済みの引数 w と 0 でない有理数 c で c·w + s は w と同じ」で決め、決まらなければ 2 通りに分けて、各場合で左辺 − 右辺が恒等的に 0 か、r = 0 の 1 次の代入後に 0 か、判定が両立しないことを確かめる。D40） | なし（存在の証明だけ。complete / special と同時に成り立てば内部エラー） | rational_split_rule, tactic_rational_split_family, negative_rational_split_examples_are_genuine, negative_no_rational_split_for_rigid_equations |
| 任意の区間をもつ族（区分的な族の一部の開区間で、f が任意の値・0 以上 / 以下の任意の値・各点で 2 つの式の一方）。病的な解の存在の証明（特殊解決）に使う | verify_arbitrary（区分的な族と同じ場合分けで、任意の区間での値 f(v) を引数ごとに独立な記号として恒等式を確かめる。0 以上 / 以下の記号の符号は区間の判定に使い、各点の選択は 2 通りに分けて同じ引数の選択をそろえる。D34） | なし（存在の証明だけ。解の集合を決めたと主張しない。complete / special と同時に成り立てば内部エラー） | arbitrary_family_verification, tactic_arbitrary_family, negative_no_arbitrary_family_for_rigid_equations, negative_arbitrary_family_examples_are_genuine |

まだ表現できない解の型（失敗の分析で見つかったもの）:
- パラメータを含む区分的な族（x ≠ 0 で 0、x = 0 で任意の c）。試作したが不採用（D30）
- 区切り点がパラメータの区分的な族（x ≥ c で x、x < c で −x）
- 半直線上で任意の関数、各点で ±x を自由に選ぶ解: 区切り点 0 で片側が x・−x・0、反対側が任意のものは、任意の区間をもつ族で
  病的な解の存在まで示せるようになった（D34）。解の集合全体（集合 S の閉包条件で決まる族など）はまだ表現できない
- 乗法的・指数型（ℚ 上のベクトル空間で作る）、2 倍で閉じた集合で決まる解、像が部分群で剰余類の代表元を任意に選ぶ解（FE-0007 型）。
  2 倍で閉じた集合で決まる解（f(2x) = x + f(x)、f(2f(x)) = x + f(x) など）のうち、ℚ が条件を満たす集合になるものは
  有理数と無理数で式を変える族で病的な解の存在まで示せるようになった（D40）。解の集合全体はまだ表現できない

## 3. 探索の手法

### 3.1 代入（事実の例化）
| 手法 | 何をするか | 効く類・例 | テスト |
|---|---|---|---|
| 基本の代入 | 0, ±1, ±x, f(x), f(0), 2x, 2, ±1/2 の組を 2 変数の事実に代入 | ほぼすべて | 全体の計測 |
| 2 変数の代入 | P(f(x), y), P(x, f(y)), P(−x, y), P(y, x), P(f(x), f(y)) など | 単射・全射の議論 | 全体の計測 |
| ずらし・和差の代入 | P(x, y ± 1), P(x + 1, y), P(x, 2y), P(x − 1, y), P(x, y ± f(0)), P(x + y, −y), P(x ± y, y), P(x, y − x), P(x ± f(0), y) | 解答で多い P(x, y + c) 型 | 全体の計測 |
| 特別な点 | 場合分けで導入した定数（f(a) ≠ 0 の a など）、f の値が定数とわかる点 | 零点・不動点を使う議論 | 全体の計測 |
| 打ち消しの代入 | f の引数を変数や 0 にする（1 次の変換、正定値化） | f(x + g(y)) 型 | 全体の計測 |
| 引数を等しくする代入 | 2 つの f の引数の差が 1 次なら解く、v·(av + b) なら v で割って解く、係数が閉じた可逆な式なら逆数で解く | f(x² + x f(y)) = f(x²) + f(xy) など | 全体の計測 |
| 分数の代入 | v := (v − r)/(c·w) など。逆数の公理で w ≠ 0 の場合、排中律と合同性で w = 0 の場合を作り、導出原理で ∀x,y の等式にする | f(x² + c·xy) = f(x)² + f(c·xy) など（y := y/x で帰着） | tactic_fraction_substitution |
| 分母が一般の式の分数の代入 | f の引数が変数 v について 1 次で係数が他方の変数 w の式 a(w)（f(y) + y、f(x) − x など）なら、v := (v − r)/a(w)、v := −r/a(w)、2 つの引数の差についても同様。t = inv(a(w)) を含む式を a(w)·t = 1 で簡約し（主項の書き換え）、逆数の公理・合同性・一次結合で「a(w) = 0 ∨ E' = 0」（InvAxiom, Congruence, LinComb）。第 0 ラウンドから | f(xf(y) + xy) = xf(y) + xy（y ごとに x := x/(f(y) + y)）、f(x² + yf(x)) = f(x)² + f(xy)（y := x²/(x − f(x)) で各点の選言 f(x) ∈ {0, x}） | tactic_general_denominator_fraction |
| 入れ子の引数を定数にする分数の代入 | f の引数（入れ子の中も含む）が c·xy なら v := K/(c·w)（K = 1, −1, この枝で f の値がわかる閉じた点）。w ≠ 0 の場合の合同性を入れ子の内側から作り（inv_items）、f の外に残る 1/w は両辺に w^k（k ≤ 2）を掛けて消す（逆数の公理で w^k·(1/w)^k = 1、LinComb）。w = 0 の場合は排中律で別に示す | P(x, 1/x)、f(s) = 0 の s で P(x, s/x)（f(x + f(xy)) = f(x) + y·f(x) など） | tactic_inner_constant_fraction |
| 規則に導かれる代入 | 1 変数の規則 f(T(v)) → …（T は f を含む）があれば、f(v) を（入れ子の中も含めて）含む 2 変数・1 変数の事実で v := T(v)（Instantiate、追加時に規則で書き換わる）。T の変数が f の中にしかない場合（f(x) + c）も含む | P(1, y) の f(f(y) + c) = y + d から y := f(y) + c。f(x f(y) + g(x)) = xy + h(x) を既知の型 f(xy + …) = x f(y) + … にする | tactic_rule_guided_substitution |
| 規則の自己合成 | 1 変数の規則 f(T(x)) = R(x)（T は f(x) を含む）に x := T(x) を代入し、内側の f(T(x)) だけを合同性で R(x) に書き換える（外側から書き換えると 0 = 0 になるので明示的に作る。Instantiate, Congruence, LinComb）。場合分けより先にも行う（後でできた規則に T が書き換えられると形が崩れるため。例: f(f(x)²) = x² から f(x⁴) = f(x)⁴ を、f(x²) = x f(x) ができる前に） | P(1, y) の f(f(y) + c) = y + d から平行移動 f(y + c + d) = f(y) + c + d（f(x f(x) + f(xy)) = x f(x) + xy など） | tactic_self_composition, tactic_early_self_composition |
| 全射性の証人 | f(u(x)) = a·x + b なら v := u((v − b)/a) で f(v) を v にする（証人の式の大きさの上限 40。f(x − f(0)²) + f(0)² が 30）。係数 a は 0 でない有理数か、逆数のわかる閉じた式（f(a) ≠ 0 の f(a) など）。2 変数の事実に加えて、x が f(x) を通してだけ現れる 1 変数の事実にも代入する | f(f(x) + …) 型、f(xf(x) + xf(y)) = f(x)² + yf(x)（f(a) ≠ 0 の点で y について 1 次） | tactic_surjectivity_chain, tactic_surjectivity_witness_large |
| f の外の部分を 0 にする代入 | v を引数に含む f を除いた部分を c₁·v + c₀ とみて、c₁ が定数でなく c₀ が c₁ で割り切れるなら v := −c₀/c₁ | f(x)² + y·f(x) = f(x)(y + f(x)) で y := −f(x) | tactic_surjectivity_chain |
| 1 変数の事実の自己代入 | −x, 0, 1, f(x), ±x², −1, x ± 1 | 1 変数の事実の整理 | 全体の計測 |
| 右辺を 0 にする代入 | 1 変数の事実から x を引数に含む最大の f の項を除いた残りを単項式の因子で割り、x について 1 次 a·x + c（c は閉じた式）なら x := −c/a（Instantiate） | f(x f(x)) = f(x)(x + f(0)) で x := −f(0)（零点の事実が出る） | 全体の計測 |
| 逆数の代入 x := K/x | 1 変数の事実（条件「x = 0」つきでもよい）の f の引数に K/x（K は 0 でない有理数か逆数のわかる閉じた式）があれば x := K/x とし、K·(K/x)⁻¹ を x に約す（逆数の公理 2 つと排中律・一次結合・導出原理で x = 0 ∨ (K/x)⁻¹ = x/K を作り、合同性で f の引数の中を置き換える）。f の外に残る 1/x は x^k（k ≤ 2）を掛けて消す。結果は「x = 0 ∨ …」。分数の代入で f の引数がちょうど K/x の形の逆数だけが残る場合は、その結果も条件つきの事実として持つ（InvAxiom, EqOrNe, LinComb, Resolve, Instantiate, Congruence） | f(x² + f(xy)) = x f(x) + x f(y) の P(x, b/x)（f(b) = 0）から x ≠ 0 で x·f(b/x) = 0、x := b/x で f(x) = 0 | tactic_reciprocal_substitution |
| 逆数のわかる係数での 1 次の代入 | 1 変数の事実の f の引数が c·x + d（c は逆数のわかる閉じた式）なら x := (x − d)/c。安くて決定的なので、場合分けより先に毎ラウンド（Instantiate） | 零点の補題の否定側: f(k) = 0, k ≠ 0 から f(k·x) = 0、x := x/k で f ≡ 0 | tactic_zero_lemma_chain |
| 条件の外せる点での例化 | 2 つ以上のリテラルをもつ事実の等式リテラル p(w) = 0 について、この枝の閉じた ≠ の事実で p(K) ≠ 0 とわかる定数 K で w := K と例化（追加時に既知の ≠ でリテラルが外れる。Instantiate, Resolve）。場合分けより先に毎ラウンド | 「f(x) = 0 ∨ f(y) − y = f(x) − x」と f(a) ≠ 0 から f(y) = y + f(a) − a（f(x + y·f(x)) = f(x) + y·f(x) の型） | tactic_discharge_conditions |

### 3.2 書き換え・消去
- 証明つきの書き換え（engine.rs）: 1 変数の単位等式を「大きい原子 → 小さい式」の規則にして、事実を正規化する。べき・逆数の規則、条件付き規則（平方和で条件を外す）
- 消去: 1 変数・2 変数の単位等式の一次結合で原子を消す
- 右辺が同じ事実の比較: c·f(A₁) = R と c·f(A₂) = R から f(A₁) = f(A₂)
- 加法性による展開: 加法性がわかった枝で f(和) を f の和にする
- 条件つきの事実の整理: 1 つの変数しか使わない 2 変数の節は 1 変数にし（Instantiate）、等式リテラルの単項式の因子を零積で分ける
  （f(x)² = 0 → f(x) = 0。ZeroProduct）。分母が一般の式の分数の代入の結論に使う
- 有理根による因数分解（elimination.rs の factor_linear_roots）: 1 変数の節の等式リテラルが f(x) の 3 次以上の多項式（係数は
  x の多項式）で、f(x) = r·x（r は小さな有理数）を根にもてば、根を見つかる限り割り出して ZeroProduct。残りが x について同次で
  判別式が負の 2 次式なら、PosComb（平方の非負結合）と三分律・MulIneq で「x = 0」に置き換え、点の条件 x = 0 をすぐ外す。
  例: f(x)³ = 8x³ から f(x) = 2x（tactic_linear_root_factoring）。変数のない事実は既存の処理に任せる
- 点の条件の除去（remove_point_conditions）は、外せなかった節も規則が増えたら試し直す（f(0) = 0 が後でわかる場合）
- 1 つの原子のべき = 0: 変数が 1 つまでの単位等式 c·a^k = 0（k ≥ 2）は、加える時点で零積の規則（ZeroProduct）で a = 0 に直す
  （べきの規則として残すと a = 0 を書き換えに使えない。例: f(0)⁴ = 0 から f(0) = 0）（tactic_power_zero_from_value_lemma）
- 大きくとる代入（substitution.rs の large_substitution。「x を十分大きくとる」議論）: 条件つきの規則（x ≥ 0 で f(x) = g(x)
  など）があるとき、小さい 2 変数の単位等式の f の引数 A が変数 v を含めば、v := 1 + R²（R は A で v = 0 とした残り）を代入した
  1 変数の事実を作る（Instantiate）。v も A も平方和で正とわかることが多く、条件つきの規則で書き換えられる（PosComb, Resolve）。
  効く類: 半直線で解が決まったあと、残りの半直線に広げる型。例: FE-0336 f(x f(x) + y f(y)) = x² + f(y²) で x ≥ 0 なら f(x) = x
  のとき、x := 1 + (y f(y))² で f((1 + w²)² + w) = (1 + w²)² + w（w = y f(y)）となり y f(y) = y²。FE_NO_LARGE で切れる
  （tactic_large_substitution）
- 平方完成の点への代入（substitution.rs の square_point_substitution。大きくとる代入の一部）: 2 変数の条件つきの事実
  「−v > 0 ∨ f(c·v + A) − … = 0」（c > 0、A はもう一方の変数の式）に v := (A − 1/2)²/c を代入する。条件 v ≥ 0 は平方、引数は
  A² + 1/4 > 0 になり、「t ≥ 0 なら f(t) = g(t)」で書き換えられる（Instantiate, PosComb, Resolve）。効く類: f(c·x² + y f(y)) = c·x² + y²
  の型（FE-0185 型）（tactic_square_point_substitution）
- 条件つきの規則の当て方（engine.rs の apply_cond_rules）: 当てはまる規則のうち、例化した右辺が小さいものから試す（照合が積の
  単項式を扱うようになって、f(y f(y) + x) → y² + x のような元の方程式に戻るだけの規則が f(x) → x より先に当たるようになったため）
- 平方和の分解（pos.rs の sos。候補を作るだけで、事実は検証核の PosComb が作る）: 各原子について 2 次の平方完成に加えて、
  定数でない項がすべてある単項式 M（原子 2 つ以上の積）のべきなら M を 1 つの原子とみなし、次数最大の「正の係数 × 平方の
  単項式」の項は平方として外して残りを分解する（例: (1 + y²f(y)²)² + y f(y) = w⁴ + 2w² + w + 1）（sos_monomial_base_and_top_square）
- パターンつきのべきの規則（engine.rs の PatPow）: 1 変数の単位等式 c·f(A(x))^k + rest = 0（k ≥ 2、c は定数、rest の原子は
  f(A(x)) より小さい。書き換え規則が作れないもの）から、規則 f(A(t))^k → −rest(t)/c を作り、正規化のたびに単項式の因子の
  f(A(t))^k（f の引数の中も含む）を書き換える（照合で t を決め、元の事実を t で例化して一次結合の前提にする: Instantiate, LinComb,
  Congruence）。以前はべきの規則を変数のない事実からしか作らず、∀x f(x)² = x² がわかっても f(f(y)² + 2x f(x)) の f(y)² を
  書き換えられなかった。効く類: f(x)² = x² などが出る型（各点で ±x の場合分けのあと、f(a) = −a の枝で f(y² − 2a²) = f(2a²) + y²
  に y := 2a を入れるとすぐ矛盾）。f の引数の中でだけ当てる（事実の最上位の f(t)^k は因数分解・各点の場合分け・「べき = 0 なら
  原子 = 0」が使う情報で、最上位でも当てると f(x)³ = 8x³ の例 f(0)³ = 0 が 0 = 0 に消えて f(0) = 0 が出なくなり、計測で 9 問
  減った）。FE_NO_PATPOW で切れる（tactic_pattern_power_rule, tactic_cond_injectivity_fixpoint, tactic_linear_root_factoring）
- 閉じた u ≠ 0 の逆数: 仮定や事実として加わったときに加えて、書き換えで新しく閉じた u ≠ 0 になったとき
  （f(b) − b ≠ 0 と f(b) = 0 から b ≠ 0 など）にも、逆数の公理で u·inv(u) = 1 を登録する（InvAxiom, Resolve）

### 3.3 場合分け（排中律など）
| 手法 | 内容 | 深さ |
|---|---|---|
| f ≡ 0 | 0 が解なら「∀x f(x) = 0」か「ある j で f(j) ≠ 0」 | 制限なし（1 回） |
| 恒等関数 | 「∀x f(x) = x」か「ある a で f(a) ≠ a」 | 4 まで |
| 単射性の補題 | 「f(x) = f(y) ⇒ x = y」か否か。否定側を閉じられなければ取り消す。単射性がわかったら y := 0 の例で零点の補題「f(x) = 0 ⇒ x = 0」も登録する（f(0) = 0 のとき）。f の値で決まる量の補題（単射性を直接与える）は第 0 ラウンドから。わかった単射性は、選言（変数のないものも）と場合分け前の因数分解のリテラル f(s) − f(t) = 0 を s − t = 0 にする（tactic_injectivity_in_disjunction） | 4 まで |
| 零点の補題 | 「f(x) = 0 ⇒ x = 0」か否か。f が式 T の値で 0 になる事実（選言のリテラルを含む）があれば場合分けより先に試す。f ≡ 0 が解で ≠ の事実のない枝では試さず「試した」とも記録しない（f(j) ≠ 0 の子で試す）。わかったら選言の中の f(s) = 0 も s = 0 にする（Instantiate, Resolve）。当てはめは場合分けより先に毎ラウンド（tactic_zero_lemma_in_disjunction） | 5 まで |
| 閉じた係数 | 係数 a が 0 か 0 でないか | 5 未満 |
| 各点の選言 | 「各点で g₁ か g₂」を候補ごとの排中律で全体の場合に（各点→全体の推論を正しく行う）。否定側の枝では反例の点 a で選言を例化する。閉じた点（a, −a など）での例化は代入を 1 回行った後（先に場合分けが増えないように） | 10 まで |
| 閉じた因数分解・変数を共有しない選言 | 因子ごとに分ける | 10 まで |

### 3.4 性質・既知の型
- 符号の議論の基本部品（elimination.rs）: 閉じた u ≠ 0 から u² > 0（Trichotomy, Resolve, MulIneq 2 回。枝で使い回す）。
  平方和の判定 prove_positive_sos: 式が「正の係数 × 平方」の和で、厳密に正の項（正の定数か u ≠ 0 の u²）を含めば正（PosComb）。
  平方でない単項式は、2 項の単位等式 α·m + β·s = 0（s は平方）で平方に置き換える（PosComb の等式の項）。
  正とわかったリテラルは選言から外す（drop_rootless）（tactic_sign_reasoning_sos）
- 各点の選言の例化（splits.rs の pointwise_instances）: 閉じた点に加えて、1 変数の事実に現れる f の引数（変数を含む式）でも
  例化し、規則で書き換えた後に正の値の判定で偽の側を外す（例: f(t) ∈ {0, t} と f(a² + y²) = a² + f(y)² から f(y)² = y²）
- 平方の値域: 変数が 2 乗でだけ現れる事実から t ≥ 0 での事実
- 符号の併合: 「x < 0 ∨ Q」と「x > 0 ∨ Q」から Q
- コーシーの方程式への帰着: 加法性 + 片側の有界性 → 1 次関数（CauchyBounded）
- 加法的な族による特殊解決: 加法性（と対合・射影の条件）がわかった葉を加法的な族で確定（tactic_additive_family_cauchy_type, tactic_involution_family）

### 3.5 帰着
- 導いた 2 変数の等式を新しい方程式として別に解き、完全解決すれば補題として取り込む（ImportLemma）。第 4 ラウンドから・1 回・最大 3 秒
- 既知の型の当てはめ（reduction.rs の apply_known_types）: 2 変数の単位等式（と「x = 0 ∨ …」の 2 リテラルの事実）が
  f(a·xy + g(x)) = a·x·f(y) + h(x) の型なら AffineXY、f(c·f(x)f(y) + g(x)) = d·y·f(x) + h(x) の型なら AffineFF で f は 1 次。
  場合分けより先に毎ラウンド（形が合わなければ検証核が拒否するだけ）。tactic_affine_ff_type も参照。
  AdditiveSquare: f(x²) − x·f(x) = 0 の 1 変数の事実があれば、2 変数の単位等式を (x, y), (x², y²), (x, y²), (x², y) と
  入れ替えたもので例化し、f(x²) − x·f(x) の定数倍を差し引いて f(x² + y²) − f(x²) − f(y²) の形を作る（例化・一次結合）。
  効く類: f(x² + y²) = x f(x) + y f(y)、f(x + y²) = f(x) + y f(y)、f(x + y) = f(x) + f(y) と f(x²) = x f(x) など
  （tactic_additive_square_type）
  型の見つけ方: 「f(α(x,y) + g(x)) = β(x,y) + h(x)」で g, h を具体的な関数にした例をソルバで解き、どの例でも 1 次の解だけに
  なる型を候補にして証明を探す（ソルバが表せない解を見落とすので、候補は数学的に確かめる。例: f(f(x)f(y)) = xy は 1/x も解）。
  効く類: f(x f(x) + xy) = f(x)² + x f(y)、f(f(x²) + xy) = f(x)² + x f(y) など（問題集の 93 問の解答が使う一般の命題）。
  規則に導かれる代入（3.1）と組み合わせて f(x f(y) + g(x)) = xy + h(x) の型にも効く（tactic_affine_xy_type, tactic_rule_guided_substitution）
- 見つけた解に導かれる補題の推測（lemmas.rs の speculate_lemmas・try_lemma）: 枝と矛盾しない多項式の解の候補がすべて満たす性質
  （f(0) = 0、奇関数、f(f(x)) = x、f(x + 1) = f(x) + c、f(1) = c、偶関数、f(f(x)) = f(x)）を、否定側を限られた時間で閉じられれば
  補題にする（排中律・AbandonSplit）。補題の側は深さを増やさず同じラウンドから続ける。探索の予定の最後の段階（幅 2 以上）だけで行う
  （tactic_solution_guided_lemmas）

#### グラフの平行移動とアフィン対称性（reduction.rs の apply_known_types）

原式の 2 変数単位等式に対し、次の十分条件を検証核で判定する。どちらも結論は
`f(x) = (f(1) − f(0))x + f(0)` だけで、係数の決定と逆の確認は既存の探索に任せる。
正規化した多項式を検査するため、変数の交換と非零有理数倍によらない。

- `AffineSquareShift`：`f(a f(x)+b B(y)+c) = d x+e D(y)+h`（a,b,d,e は非零有理数、c,h は閉じた項）。
  B,D は y², f(y)², y f(y), f(y²) のうち少なくとも一方が y² または f(y)²。
  f(y²) は f(y)² との組のみ許す。平方の差で全実数の平行移動を得て加法性へ帰着し、
  二次部分の符号または偏極で線形性を得る。例と検証は `tactic_affine_square_shift`。
- `AffineGraph`：`f(a X(x) Y(y)+G(x)) = b U(x) V(y)+H(x)`（a,b は非零有理数）。
  (Y,V) は (y,f(y)) またはその逆。(X,U) は (x,x)（順向きでは a=b が必要）、
  または (x,f(x)) とその逆。混合型では x が倍率になる側の切片が x,f(x),f(x²) の積の
  非零有理数倍（空積も可）であることを要求。グラフの対称性から平行移動を導く。
  非線形な乗法的関数や逆数関数を排除できない無切片の混合型には適用しない。
  例と検証は `tactic_affine_graph`。両規則の証明は kernel.rs の各メソッド直前を参照。

### 3.6 解の形の確定
- f(x) = g(x) の規則が得られたら、パラメータの自己整合性を確かめて mark_solution
- 区分的な葉（負・0・正の側の事実がそろう）、加法的な葉

### 3.8 対称性・値の補題・平行移動型（shift.rs）
| 手法 | 何をするか（使う規則） | 効く類・例 | テスト |
|---|---|---|---|
| 入れ替えの差 | 2 変数の事実 p(x, y) と、x と y を入れ替えた例の差 p(x, y) − p(y, x)（Instantiate, LinComb）。入れ替えた例は既知として加えないので差を別に作る | 右辺が x, y について対称: f(xf(y) + f(xy)) = xy + f(xy) から f(xf(y) + f(xy)) = f(yf(x) + f(xy)) | tactic_swap_difference_and_value_injectivity |
| ずらしの差 | 2 変数の事実 p(x, y) と、ずらした例 p(x, y ± 1)、p(x ± 1, y)、平行移動の事実 f(x + K) = a·f(x) + b の閉じた K でのずらし（追加時に規則で書き換わる）の差。そろえる係数は有理数か閉じた式。項が減るか、変数そのものの f（f(x), f(y)）が減るものを加える（Instantiate, LinComb） | f(xf(x) + xy) = x² + f(x)f(y) と f(t + 1) = f(t) + 1 から f(xf(x) + xy + x) = f(xf(x) + xy) + f(x)、さらに分数の代入で加法性 | tactic_shift_difference |
| f の値で決まる量の補題 | 1 変数の事実 c·f(g(f(y))) + R(y) = 0 から「f(y) = f(z) ⇒ R(y) = R(z)」（EqOrNe, Congruence, LinComb）。結果がちょうど「y = z ∨ f(y) ≠ f(z)」なら単射性として登録 | P(1, x) 型の事実 f(2f(x)) = x + f(x) から単射性 | tactic_swap_difference_and_value_injectivity |
| 条件つき単射性の当てはめ | 「Q(x, y) ∨ f(y) ≠ f(x)」を、変数のない事実・小さい 1 変数の事実 f(s₁) = f(s₂) に代入して導出原理で Q(s₂, s₁)（Instantiate, Resolve）。1 回 scaled(40) 個まで | f(f(x)²) = x·f(x) から「f(a) = f(b) ≠ 0 なら a = b」 | 全体の計測 |
| 平行移動の補題 | f(x + A(y)) = f(x) + B(y) から「A(y) = A(z) ⇒ B(y) = B(z)」と、x := x − A(−y) の 2 例の差による周期の補題 f(x + A(y) − A(−y)) = f(x) + B(y) − B(−y) | 平行移動型 f(x + T(y)) = f(x) + S(y)（ただし対象の多くはまだ解けない） | 全体の計測 |

### 3.9 病的な解の候補（finalize.rs の find_arb_candidates・find_qsplit_candidates）
| 手法 | 何をするか（使う規則） | 効く類・例 | テスト |
|---|---|---|---|
| 有理数と無理数で式を変える族の候補 | 0, x, −x と見つけた解の式（パラメータに 0 と 1 を入れたもの）から異なる 2 つ g₁, g₂ を選び、「有理数で g₁、無理数で g₂」を verify_rational_split で確かめ、最初に通ったものを病的な解の存在（special_exist）として報告する。探索の終わりに毎回試す（解の集合を決めたのに通れば健全性の警告） | f の値と引数が有理数係数の 1 次式でだけ結ばれる型（f(2f(x)) = x + f(x) は有理数で x・無理数で −x/2、f(2x) = x + f(x) は有理数で x + 1・無理数で x、f(x + x f(y)) = f(x) + f(x) f(y) と f(f(x) + f(y)²) = f(x) + y f(y) は有理数で x・無理数で 0） | tactic_rational_split_family |
| 任意の区間をもつ族の候補 | 区切り点 0 で、片側を g ∈ {x, −x, 0}、反対側を「任意の値・0 以上・0 以下・各点で x か −x・0 か x・0 か −x」とした 36 通りを verify_arbitrary で確かめ、最初に通ったものを病的な解の存在（special_exist）として報告する | f の引数がいつも 0 以上になる型（f(x² + f(y²)) = x² + y²、f(f(x) + f(y)²) = f(x) + f(y)²）、f の値が 2 乗や t·f(t) でだけ現れる型（f(x)² = x²、f(x f(x) + y f(y)) = x f(x) + y f(y)） | tactic_arbitrary_family |

### 3.7 時間と幅
- 反復拡幅: 探索幅 0.5 → 1 → 2 を時間の 25% / 35% / 残りで独立に解き直す。残り時間があれば幅を倍にして続ける（上限 16）
- 補題の試行（零点の補題・単射性・解に導かれる推測）の否定側の枝は持ち時間が短いので、その中では補題の推測をしない（in_trial）
- 実験用の切り替え（既定では何もしない）: FE_NO_SPEC（補題の推測）、FE_NO_INJ（単射性の試行）、FE_NO_ZINJ（零点の補題の試行）、
  FE_NO_IDSPLIT（恒等関数の場合分け）、FE_NO_REDUCE（帰着）、FE_NO_PATPOW（パターンつきのべきの規則）、FE_NO_LARGE（大きくとる代入）で仕掛けを切り、FE_ZINJ_DIV・FE_ZINJ_SECS・FE_ZINJ_DEPTH で零点の補題の
  試行の持ち時間と深さを変える。CI のワークフローの入力 toggles で指定する。切った計測では、零点の補題の試行が最も効いている
  （切ると 11 問減る）
- 条件つきの単射性（f の値で決まる量の補題「f(y) = f(x) なら Q(x, y)」）の当てはめは、単射性・零点の補題と同じく場合分けより
  先にも行う（導出原理だけで安い。各ラウンドの最後だけだと、根の枝で場合分けが先に起きて使われない）。当てはめで f(0) = 0 などが
  出るとほかの事実が当てはめられる形に書き換わるので、新しい事実が出なくなるまで繰り返す（最大 3 回）。1 変数の事実を先に、
  変数のない事実とは別の予算で（合計は以前と同じ）。当てはめる事実の大きさの上限は 48（tactic_cond_injectivity_fixpoint）。各ラウンドの最後にも
  零積の分解を行う。右辺が同じ 2 つの書き換え規則 f(A₁) → R、f(A₂) → R（例: f(x²) → x f(x)、f(f(x)²) → x f(x)）
  の組にも当てはめる（差 f(A₁) − f(A₂) = 0 は正規化で消えるので一次結合で作って前提にだけ使う。小さい組から、1 回に scaled(8) 組、
  枝ごとに scaled(16) 組まで）（tactic_cond_injectivity_rule_pairs）。規則の根での例にも当てはめる: 1 変数の規則
  f(A(x)) → f(B(x)) + p(x)（p は x の多項式）で p の有理根 x₀ では f(A(x₀)) = f(B(x₀))。この例は規則に吸収されて事実として
  残らないので、例化した事実を前提にだけ使う（f(f(x)²) → f(0) + x² の x₀ = 0 で f(f(0)²) = f(0) から f(0)⁴ = 0。照合が積の単項式を
  扱うようになって、P(0, 0) の f(f(0)²) = f(0) が規則で 0 = 0 に消えるようになったため）（tactic_cond_injectivity_fixpoint）
- 速さ（結果を変えない実装の工夫。engine.rs・matching.rs）: 書き換え規則は照合用に変数を移した左辺（pat）を作るときに 1 回だけ
  持ち、左辺が変数を含まない規則は一致だけを見る。照合の中の代入の適用は、決まった変数を含まない式を作り直さない。新しい規則を
  入れたら正規化のキャッシュを丸ごと消す（項目ごとに照合するより速い）。gdb でスタックを採る簡易プロファイルで重い箇所を探した
- 照合（matching.rs）: パターン変数 v の係数が閉じた式（a·v など、場合分けで入れた定数を含む）の 1 次の形も、残りを係数で
  割り切れるときに v を解く（照合は候補を作るだけで、書き換えは検証核の例化で行う）。パターン変数を含む原子に他の因子が掛かった単項式
  （x·f(x)、x·f(y)、f(x)·f(y)、f(x)² など）も照合する: その原子を対象の単項式の因子に現れる同じ種類の原子と順に対応させて
  引数を照合し、原子が閉じた式になったパターン全体の照合を続ける（以前はこの形の単項式で照合を打ち切っていたため、
  f(x·f(x)) → f(x²) のような規則が対象に当たらなかった。FE-0336 型 f(x f(x) + y f(y)) = x² + f(y²) で f(x²) = x² + f(0) が
  すぐ出る）。テスト: matching.rs の product_with_pattern_atom

## 4. 足りない手法の系統（失敗の分類との対応）

評価セットで今も解けない問題の、解答が使う手法（既見の答えが普通の問題 98 問、重複あり）:

| 系統 | 問題数 | 今の状態 |
|---|---|---|
| 符号・不等式の議論（矛盾のための比較、平方 ≥ 0、十分大きい値、奇偶で反対側へ） | 64 | 平方の値域・符号の併合・正定値化だけ |
| 特別な点の代入（f(a) = 0 の a、f(a) = f(b) の 2 点、f(a) ≠ 0 の a） | 51 | 場合分けの定数で一部 |
| 単射・全射の議論の連鎖 | 38 | 単射性・零点の補題、全射性の証人、f の値で決まる量の補題からの単射性、条件つき単射性（3.8） |
| 分母に変数・f を含む分数の代入 | 24 | 分母が変数のもの、分母が他方の変数の一般の式のもの（3.1）。結論の f の引数に分数が残る代入（P(a, (a − f(a))/a) など）はまだ |
| 他の問題への帰着 | 22 | 帰着先が未解決のことが多い |
| 各点の場合分け | 14 | 候補ごとの排中律 |
| 対合の利用 | 11 | 書き換えで一部 |
| 平行移動型 f(x + T(y)) = f(x) + S(y) の推論（評価で 11 問） | 11 | 平行移動の補題（3.8）を入れたが、対象はまだ解けない。全射性・周期性・単射性の連鎖と、平行移動の量の集合の議論が要る |
| 帰納法（整数・有理数倍） | 3 | 検証核に規則がない |

## 5. 入力の一般化についての前提（拡張するときに変える場所）

- 定義域・値域は ℝ（検証核の三分律・平方の値域・区分的な族の検証が ℝ を前提にしている）
- 変数は x, y の 2 つ（検証核の Axiom は 2 変数。探索の代入は 2 変数前提。事実は 3 変数以上も表せる）
- 未知関数は f 1 つ（Atom::F が 1 種類）
- 方程式は等式 1 つ（不等式・連立は未対応。検証核の節は不等式リテラルを持てる）
- パーサ: 問題集の文法に厳密な parse_strict と、一般の式を読む parse_general

### 積を独立変数にする・有理数値の加法的関数を使う

- `AffineProduct`（reduction.rs, kernel.rs）：原式の一方を非零に固定し、
  t=xy を独立変数とする。f(a f(t)+G(x))=b t+H(x) では平方による
  平行移動を使う（x=0 の代わりに ±2x と ±x を比較）。
  右辺が b y f(x)+H(x) なら、全単射とアフィン変換の不動点を使う。
  f(a t+c x²+C)=b f(t)+d D(x)+H では平方または混合項の偏極を使う。
  係数は非零有理数、C,H は閉じた項。D(x)=x f(x) のとき d=2c は
  非自明な導分を除外できないため拒否。結論はアフィン性のみ。
  テスト：`tactic_affine_product`, `affine_product_checks_scales_and_residuals`。
- `AddKind::RankOne`（solve.rs, kernel.rs）：従来の病的解の検証が
  通らなかったとき、f(t)=a t+b P(t) を試す。P は有理数値の加法的関数で
  P(1)=c。a∈{0,±1}, b∈{±1,±2}, c∈{0,±1} の36通り。
  P の値を有理数係数として外に出す厳密な展開が左右一致したときに限り
  存在を認める。原式の葉を閉じるためには使わない。
  テスト：`tactic_rank_one_image`, `rank_one_requires_rational_factors_and_nonzero_weight`。

### 二次形式によるグラフの移動（AffineOrbit）

原式の単位等式を左右の変数の役割を入れ替えて検査する。`v=(y,f(y))` として
`f(V(x)+B(v))=W(x)+D(v)` の B,D は有理係数の二次形式。以下は十分条件。

- 全域型：V は x の非定数アフィン式、または V が f(x) の非定数アフィン式で
  W は x の非定数アフィン式（閉じた加数を許す）。一方の二次形式が座標の平方の
  非零倍で、(B,D) の極化行列の係数行列同士の交換子が可逆、跡が y の非零倍
  または全射性を確認した場合の f(y) の非零倍。平行移動群が全実数倍で閉じる。
- 半直線型：V=a x²、B=b y f(y)、D=d y²。移動が全域に延長できなければ、
  片側有界性で移動の傾きが一致する。
- 比例型：V が f(x)、W が x の非定数アフィン式、B,D が y f(y) の非零倍。
  移動を保つ倍率環上で全実数が次数2以下の整元であることを使う。

証明は kernel.rs の affine_orbit 直前。定数倍は非零有理数。検査成功時も得られるのは
アフィン性だけであり係数の決定・逆の検算は従来通り。テストは
`orbit_rejects_degeneracy_and_extra_terms`, `tactic_affine_orbit`。

### 半直線と混合倍率（LinearRay / LinearScale）

原式の単位等式のみを対象に、変数交換と左右の移項・定数倍を許し、
全単項式を照合する。結論は f(x)=f(1)x のみ。解の逆検算は共通処理で行う。

- LinearRay（a>0, b,c,d≠0）:
  f(ax²+b f(y²))=cx²+d y f(y) は半直線同士の切片を比較。
  f(ax²+b f(y²))=cx f(x)+dy² は二段の平行移動で加法性を得て偏極（c≠2a）。
  f(ax²+b f(y))=cx f(x)+d f(y) は像の差で生成した移動群と混合積の差分を使う。
- LinearScale: G(x)=ax+b f(x), ab≠0。
  f(G(x)f(y))=x(cy+d f(y))（c,d 同時零でない）、または c y f(x)（c≠0）。
  全単射でない場合を先に除き、変数分離から乗法的な写像を得て平方を比較する。

証明は kernel.rs の各規則の直前。核テストは linear_ray_checks_support_and_polarization,
linear_scale_checks_both_factors。探索テストは tactic_linear_ray, tactic_linear_scale。
線形性の証明だけでは無理数の傾きを含む解を列挙できない場合がある。

### 値域のアフィン作用と対数基底上の任意性

- AffineImage（kernel.rs / apply_known_types）: 原式が
  f(G(x)+B(x)f(y))=W(x)+d x f(y)（d≠0）で W が偶関数かつ W(0)=0、
  または W が x^n f(x)^m の非零倍（m>0）で B が f(x) を因子にもつとき。
  像を保つ全倍率のアフィン作用の交換子と共通不動点から、定数関数または全射と
  分かる。いずれもアフィン性のみを得る。変数の交換を許し、残余項も検査する。
- LogMap（piecewise.rs / solve.rs）: 全域を単一区間として、点ごとでなく
  対数のハメル基底上に自由度を置く。f=kχ、χ(0)=0、非零 t では
  χ(t)=sgn(t)exp(A(log|t|))。A は 1..=bound の対数を固定する Q 線形の対合または
  射影。χ に適用する零または単項式だけを展開し、係数の分子・分母の絶対値は
  bound 以下を要求する。k は ±1, ±2, ±1/2, 3, 1/3、bound は 1,2,7,127 を探索。
  全解を確定する葉には使わない。理論上は無数の自由度をもち、数値評価は不要。
  他の ArbPiece と混ぜることはできない。負のテストでは別実装の素数の指数操作で
  具体的な有理数値を厳密に確かめる。

テスト: affine_image_requires_full_action_and_valid_intercept, tactic_affine_image,
log_map_checks_composition_constants_and_domain, tactic_log_map,
log_map_members_change_rational_values_and_preserve_products。

### 像による倍率と、積の再変数化に伴う原点の欠落

いずれも原式の単位等式の全項を検査し、変数交換・非零有理係数を許す。
結論はアフィン性のみ。解の係数決定と逆の検算は通常の処理で行う。

- AffineDilation: f(G(x)+b V)=H(x)+d f(x)f(y)。
  V=x f(y), H=c x², G=a x² または a f(x)² なら、重なる半直線で傾きを比較。
  V=y f(x), H=c x², G=a x² または f(x) の倍数なら、像によるグラフ変換の
  交換子と共役でグラフの全入力の移動を得る。
  V=y f(x), H=c f(x)², G=a x², c≠−d なら、同じ交換子を移動の前後で引く。
- AffinePunctured: x≠0 に限って t=xy とし、
  f(a x f(x)+b f(t))=c x²+d f(t) は像に半直線が含まれることから切片を比較。
  f(a f(x)²+b t)=c x f(x)+d f(t) は二次写像の差を使って移動を合成し、
  原点の欠落は整数回の移動後の一次差分を用いて補う。

証明は kernel.rs の各規則直前。テストは dilation_checks_sign_factor_and_exception,
punctured_checks_exact_support, tactic_affine_dilation, tactic_affine_punctured。

### 平方像・有限例外・実代数的数・有界な符号選択

- LinearTail: f(a x f(x)+b f(y)²)=c R(x)+d y² で係数が正、R=x², f(x)², f(x²)。上方半直線上の下界を使い、全ての正の出力移動で傾きが等しいことから線形性を得る（linear_tail_checks_support_and_signs, tactic_tail_and_cofinite）。
- AffineCofinite: f(a x f(x)+b f(P))=c x f(x)+d P、P は y について一次の有理係数多項式。傾きの零点が有限なので、平行移動群の整数差分で例外を取り除き、倍率環上の整性を使う（cofinite_checks_free_variable, tactic_tail_and_cofinite）。
- verify_algebraic_split: 実代数的数と超越数で別の多項式。実代数的数体上の一変数の非定数多項式は超越数を超越数に写す。多項式の引数を含む型に使う。存在専用（algebraic_split_rejects_ambiguous_products, tactic_algebraic_and_bounded）。
- bounded_choice: 有界区間で既存の多項式解の符号を各点独立に変更。単項式の絶対値の上界を使い、外側の関数の引数がこの区間に入らない場合などを判定。存在専用（bounded_choice_requires_separation, tactic_algebraic_and_bounded）。両存在証明を independently_check_algebraic_and_bounded_witnesses で独立にも確認。

### 符号の枝・積の代入を含む像の変換

- SignedRay：正の係数で、平方項と f(kxy), f(x)f(y) が対応する型。係数の整合条件は kernel.rs の signed_slope。非負域が mx、負域が同じか符号反転の二択に限られる。f(−1)=−m か否かで分け、必要性の導出と独立に verify_solution と verify_piecewise で両候補を検算して葉を閉じる（signed_ray_requires_correct_branch_and_balanced_terms, tactic_signed_ray）。
- AffineTransport：f(G(x)+b f(P(x)y))=c f(x)+d x f(y)、G 非定数多項式、P(1)=1、bcd≠0。像の自己同型が共通不動点を持つ場合を係数比較で除き、定数でなければ全射。x=1 の式でアフィン性を得る（affine_transport_checks_slice_and_nonconstant_shift, tactic_affine_transport）。

### 自由な引数に沿う移動、非零の台と半直線（第9周）

- MixedShift と PolarShift：P=A(x)+b x^n y（b≠0、n≥0）で f(P+aR)=f(P)+cS。
  R=S=xf(x) の場合は非零値をとる非零点の有無で分ける。存在すれば移動群の倍率環を用い、
  なければ原点での一つの値だけを任意とする。PwFamily の区切りが 0 だけのとき、
  点の Const(1000) は一つの実パラメータ。verify_piecewise は記号のまま全称検査する。
  R=f(x)²,S=x² の場合はグラフの移動を極化し実数体の自己準同型に帰着。
- SquareSupport：f(a x²+b f(y)²)=c xf(x)+d yf(y)。非零値上の単射性と非負域の平行移動で零点を特定し、加法性を示す。
- RayComposition：f(a xf(x)+b f(t))=c x²+t/b（t=k y^(2n), n≥1）または
  f(a f(x)²+b x f(y))=c x²+f(kxy)。片側での対合又は値域の包含を出発点に、遠方での直線性から全域で線形と示す。
- 係数は移動型では非零有理数、後二規則では正の有理数。全て変数交換可。
  証明は kernel.rs の各メソッド直前。探索テストは tactic_mixed_shift, tactic_polar_and_ray。
- GraphTranspose：g=f/c，U(x)=x+g(x)，W(x,y)=U(x)(ay+bf(y)+d)+py+qf(y)+r。
  c≠0, a≠bc で g(W(x,y))=W(y,x) なら W の像で g は対合となる。U はこの対合に不変なので U が定数か W が対称。どちらでも f はアフィン。tactic_graph_transpose を参照。

### 台上の作用と逆数での交換（第10周）

両規則とも二変数の単位等式について変数交換・左右の移項・全体の非零定数倍を許すが、正規化後の式を残余項も含めて照合する。係数は有理数。解の係数の決定と十分性の検証は元の処理に委ねる。

#### SupportAction（support_action_checks_exact_shape, tactic_support_action）

a,b,c,d>0 とし f(af(x)(x+y))=W(x)+df(x)f(y)、W(x)=cxf(x) または c f(bx²)（後者は 2a≠d）を仮定し、アフィン性だけを結論する。z=f(0), S={x:f(x)≠0} とおく。y=−x で W(x)=z−df(x)f(−x)。

1. W=cxf(x)。z≠0 なら S=ℝ であり、±x の式を引いて x≠0 で f(−x)=−f(x)。すると y=0 の式で ±x の左辺は等しいが右辺の差は 2dzf(x)≠0。従って z=0。x∈S なら f(−x)=−cx/d、もう一度適用して f(x)=cx/d。S が空でなければ x∈S を固定し任意の零点 y と 0 を比較すると、同一の非零値が出る。S での単射性から y=0。よって線形。
2. W=c f(bx²)。x∈S に対し X=af(x), D=df(x) と書き、(u,v)↦(X(x+u), W(x)+Dv) を考える。横成分が全単射で、原式によりグラフの自己同型。

**縦作用が非可換の場合。** 交換子はグラフの移動 (h,k), k≠0。このとき像は無限。グラフの移動の横成分の群 L は共役により各 X 倍に閉じる。t∈S を T=af(t)≠1 で固定する。二つの作用の積と逆順の積を比較して
C(x)=(1−T)Xx−(1−X)Tt∈L (x∈S)。
任意の実数 x に対し f(x+nh)=f(x)+nk なので C(x+nh) は整数 n の二次以下の式で、高々一つの例外を除き L に入る。三階差分が 0 なので例外も L に入る。差 C(x+h)−C(x) から x=0 の同じ差を引き、さらに (1−T)(X−af(0))h∈L を引けば (1−T)akx∈L。従って L=ℝ で F=f−z は加法的。y=x,0 の比較で W=d(f(x)−z)²+z−dz²。F は非負域で下に有界なので非負域で非負（負値があれば自然数倍が矛盾）。単調性により線形。

**縦作用が可換の場合。** W≡0 なら z=0 で S⊂(−∞,0)。S が空でないと仮定する。x∈S で y=x とすると 2Xx∈S より X>0。各横作用は S を S に全単射で写し、上限 U≤0 を固定する。U=X(x+U) より U≠0、X=U/(x+U)。従って 1/f は S 上、傾き a/U の一次式。S が単集合なら上限が S に入り x=U で X=1/2、かつ y=x で D=1。ゆえに 2a=d。
ここで単集合 S={U} なら f(t)=0 (t≠U), f(U)=1/d, a=d/2 を満たし得るため、**この場合を係数で除外する必要がある**。a≠d/2 を仮定すれば S は二点以上。1/f(X(x+y))=1/(D f(y)) の y∈S での傾きから XD=1、従って X が一定となり矛盾。

W≢0 なら台上のどこかで W≠0（台外 W=z、z≠0 なら W(0)=cz）。D が全て 1 なら像は有限で非零の平行移動は不可能。したがって可換性により縦作用は共通不動点 p≠0 を持つ。W=p(1−D) (x∈S)。±x∈S なら W の偶性で f(x)=f(−x)、z−df(x)²=p(1−D)。x∈S,−x∉S なら W=z で D は固定。よって像が有限。定数解は既にアフィンなので、像に二点以上あるとする。像の直径より |D|=1。z≠0 なら W(0)≠0 なので dz=−1、W(0)=−2/d。0 が像にあれば −2/d も像に入り矛盾。0 が像になければ全ての x で f(x)=f(−x)、W=−2/d が一定で D も一定となり矛盾。
z=0 なら W≠0 の点で D=−1、W=−1/d。縦作用が 1/d を −2/d に写すので像は {0,−1/d}。S 上は全て D=−1、W=−1/d、S は正負対称。x,−x の作用の差から 2Xx は周期、共役で 2x も周期。横作用は台と補集合を交換するから y∈S に対し 2X(x+y) も周期であり、全実数が周期となり矛盾。

#### ReciprocalScale（reciprocal_scale_requires_matched_arguments_and_weights, tactic_reciprocal_scale）

f(a x f(y))=d (y f(bx)+f(bxy))、abd≠0。bx を x と改め A=a/b とする。
x=0 より f(0)=0。零関数でないなら y=1 より s=f(1)≠0、x=1 で f(A f(y))=d(sy+f(y)) なので単射。
y≠0 のとき (xy,1/y) と比較すると f(t f(y)/(y f(1/y)))=y f(t) が全 t で成立。
任意の u≠0 に y=f(u)/s を使い t=1 とすれば、単射性で比は u である。従って M=f/s は乗法的。M(As)=2d なので x=1 の式は M(M(y))=(y+M(y))/2。左辺が乗法的だから y² と比較して (y−M(y))²=0。よって f(x)=sx。

### 像と安定化群による根の全解証明（RangeForm）

kernel の range.rs と Kernel::classify_range が原式の差を非零定数倍・移項・変数交換を許して全項照合する。
RangeForm は根だけの双方向の証明。探索は形の判定を要求するだけで係数・解を渡せない。
Conclusion.range_form がある場合はそれが全解の記述であり、families はそのうち多項式代入で
再検算したものに限る。従って非多項式部分を落として ImportLemma することは検証核で拒否する。
CLI の families と日本語の証明文は RangeForm 全体を表示する。次はいずれも正則性を仮定しない。

1. **UpperRay**：f(b f(P(x,y))+a f(x)^n)=f(P(x,y))+a s^(n+1)x^n。
   a>0, b≠0, s=1/b、n≥2 偶数（探索上限32）、x≠0 を固定すると P は y について全射。
   実装では y の最高次数が奇数でその係数が x の非零単項式であることを要求する。
   g=f/s, A=a s^n>0, I=g(R)。任意の v∈I, x≠0 に対し
   g(v+A g(x)^n)=v+A x^n。ゆえに (v,∞)⊂I。異なる x の半直線上で g(t)−t は
   一定の共通値 C。十分大きい x で C=A(x^n−(x+C)^n) だから x^(n−1) の係数から C=0。
   非零 x で g(x)=±x、各 (v,∞) で g は恒等。x=0 で g(0)≠0 なら左の引数は
   g(P) より大きく値が一致しない。従って g(0)=0、正の入力は固定され負の出力は
   同じ負の入力からしか来ない。I は 0 を含む上方閉集合、I 上は恒等、外で符号反転。
   逆にそのような I を任意に選ぶと、引数は g(P) 以上で I に属し両辺が一致する。
   I=R、[c,∞) (c≤0)、(c,∞) (c<0)。固定区間ごとの選択ではなく境界を連動させる。

2. **Multiplier**：独立な奇数次の一変数多項式 X,Y を変数に取り直して
   f(X+aX f(Y))=f(X)+bX f(Y), ab≠0。g=a f とすると g(x)−bx は倍率 1+g(y) で不変。
   倍率 0 があれば g(x)=bx+C。なければ倍率が生成する乗法群 H 全体でも不変。
   H={1} なら g=0。他の場合は h₀≠1 を H から取る。任意の r≠0 について x=r/b として
   Tᵣ(h)=1+g(hx)=rh+1+g(x)−r は H を H に写す。Tᵣ(h₀)−Tᵣ(1) から H−H=R。
   H+t⊂H なら反射 T₋₁ が自己逆だから共役で H−t⊂H。よって t は周期。
   t≠0 なら任意の h∈H について th も周期（hH=H）で t(H−H)=R も周期、0∉H に反する。
   従って H を H に送る平行移動は恒等のみ。Tᵣ と T₁/ᵣ の両合成は恒等で全単射。
   同じ傾きの自己同型は商を取ると平行移動なので一意。Tᵣ は h↦h₀h と可換で切片が 0。
   よって g(x)=bx−1 (x≠0) で g(0) は自由。零、直線、最後の族はどれも代入で成立。
   最後の族で倍率 0 が現れれば g(0)=−1 なので直線に含まれる。

3. **Idempotent**：同様に X,Y は独立な奇数次の一変数多項式。
   f(a f(X)+aX f(Y))=f(X)+f(XY), a≠0。g=a f で P(x,y): g(g(x)+xg(y))=g(x)+g(xy)。
   g(u)=g(v) なら P(x,u),P(x,v) の比較で g(xu)=g(xv)。非定数なら g(u)=g(0) は u=0 のみ。
   s=g(1), b=g(−1), z=g(0)。P(1,y) より s+g(y) は固定点。P(−1,−1) から z=b+s、
   従って g(z)=z=g(0) で z=0。P(x,0) から g(g(x))=g(x)。g(h)=s なら g(−h)=b、
   P(h,−1) から g(s−hs)=0、s≠0 より h=1。u≠0 なら g(u)=g(g(u)) に倍率 1/g(u)
   を用い g(u/g(u))=s、従って u=g(u)。定数解は零のみ。零と恒等はどちらも成立。

テスト：range_upper_accepts_odd_slice_rejects_singular_and_unbalanced、
range_multiplier_checks_independence_and_offsets、
range_retraction_checks_full_product_and_outer_coefficients、tactic_range_forms_outside_corpus。

### 積の分離（第12周B）

検証核 range/products.rs。既存の classify_range の根専用証明書に二つの定理を追加。
等式全体の係数を正規化して照合し、各解も verify_solution に渡す。探索側は
最初から集合を受け取らず、検証核以外では解の完全性を確定しない。

**product_character**（product_character_requires_both_terms_and_complete_real_roots）。
x,y はそれぞれ独立な奇数次一変数多項式に置き換えてよい（各々全射）。
f(A f(x)f(y)+D f(xy))=Bxy+C f(xy)、ABC≠0。y=1 で単射、
(x,y) と (xy,1) を比べると f(x)f(y)=s f(xy), s=f(1)≠0。
m=f/s は乗法的で H(x)=Bx+Cs m(x)=s m((As²+Ds)m(x))。
H(x)²=H(1)H(x²) は定数倍が零でも成立し、BCs(x−m(x))²=0 を得る。
よって直線のみ。代入すると As³+Ds²−Cs−B=0 が必要十分。
実装は ±n/j (1≤n,j≤12) に根が見つかり、残りの二次式の実根が
全て有理数の場合のみ証明を発行。判別式は厳密比較し、平方根は二乗で再確認。

**product_orbit**（product_orbit_requires_odd_surjection_and_odd_difference）。
p は正の奇数（実装は31以下）、0≤r<p は偶数、ABCD≠0。変数交換可、
y は独立な奇数次一変数多項式に置換可。
f(x^r f(x)(A x^(p−r)+B f(y)))=f(C x^(p+1))+f(D x^(r+1)y)。
非定数なら非零点での零値は右辺から不可能。f(0)≠0 と仮定して
y=0, A x^(p−r)=−B f(0) と置けば f(C x^(p+1))=0 で矛盾。
f(u)=f(v) は任意倍率で保存（D x^(r+1) が全射）。uv≠0 なら
h=v/u について f(ht)=f(t)。x→hx で右辺は不変なので、y=1 とし
A x^(p−r)=−B f(1) で左の引数を零にすれば、変更後も引数は零。
h^(p−r)=1、従って h=1 で単射。y=0 より f(x)=Cx/A。
逆に零は常に解、直線は B(C/A)²=D のときのみ解。

両定理の探索・再検証・表示の結合試験：tactic_product_classes_outside_corpus。

### 13A 二切片の単射照合 (slice_pair)
二変数等式の差から外側の f を一つ分離し、変数交換と t=1,−1,2 を試す。
a,b,k≠0、d=a²/b、H(u)=au+bf(u)、c=f(t) に対し、片方の変数を t に固定した二式が
f(cH(u))=k f(u), f(H(t)f(u))=dcu+(k−dt)f(u) となればよい。
第1式より H は単射。両引数を H で写すとどちらも a²cu+(abc+bk)f(u) なので cu=tf(u)。
従って解は直線 m u のみで、m=0 または bm²+am=k/t。実根を有理数で尽くせるときだけ進み、
全候補を元の式全体で verify_solution する。一つでも不合格なら分類を返さない。
切片上で消える任意の項も、直線に対する検算が通れば許す。探索量制限は失敗側にのみ働く。
テスト: slice_pair_checks_both_slices_and_the_unsliced_equation, tactic_slice_pair_outside_corpus。

### 14A 二乗シフトの加法群 (square_shift)
P,Q は互いに異なる変数の奇数次一変数多項式。a,b,k は非零有理数。
f(P+a f(k Q²))=f(P)+b Q f(Q) の全項を比較する。項数・次数上限は探索のみ。
テスト: square_shift_checks_independence_surjectivity_and_all_terms, tactic_square_shift_outside_corpus。

独立な奇数次の一変数多項式はそれぞれ全射なので変数を取り直す。
 f(x+a f(k y²))=f(x)+b y f(y)。
g(x)=ak f(x/k), β=b/k≠0 と置けば g(x+g(y²))=g(x)+β y g(y)。
±y の比較で非零点では奇関数。p=g(0) は周期なので g(p)=g(−p)=p より p=0。

D を g の値で生成する加法群とする。奇性より g(y²) とその負で生成できる。従って t∈D なら g(x+t)=g(x)+g(t)（平行移動の増分を x=0 で評価）。
V=span_Q D 上に g|D を有理線形に延長した作用素を T とする。実際 n v∈D となる正整数 n で T(v)=g(nv)/n とすれば加法性から選び方によらず、T(V)⊂V。V 全体で g=T とはまだ仮定しない。
T(g(y²))=β y g(y) より y g(y)∈V。t∈D と任意の x で y=x±t の差を取ると
T(g((x+t)²)−g((x−t)²))=2β(xT(t)+t g(x))。
xt∈D なら左辺は 4T²(xt)。特に c=g(1) として x=1 を用い、有理線形に延長すると
2T²(t)=β(T(t)+ct) (t∈V)。
従って cV⊂V で T は c 倍と可換。x,t,xt∈V なら共通の整数倍で x,t,xt を D に入れられるので、上の差の式を整数倍した二変数に適用して割ると
T(xt)+cxt=xT(t)+tT(x)  …(＊)。

任意の t∈V で s=T(t) と置く。整数倍で D に戻せば ts∈V。よって sT(s)=β(s²+cts)/2∈V から s²∈V。
c=0 なら T(s)=βs/2 だが (＊) より T(s²)=βs²。作用素の二次式から s=0。すると β y g(y)=0 で零解になる。
c≠0 なら (＊) より tT(s)=T(ts)+cts−s²∈V、ゆえに ct²∈V。平方差を使うと cVV⊂V、従って W=cV は積で閉じ、T と c 倍でも閉じる。
W 上で δ=T−cI とすると (＊) は積の微分則で、δ²=(β/2−2c)δ+(βc−c²)I。δ²(u²) を微分則とこの式で計算し比較すると 2δ(u)²=(βc−c²)u²。同じ式を u² に使い δ(u²)=2uδ(u) を代入すると、非零 u∈W で βc=c²（c²∈W なので存在）。よって c=β、δ=0。T が c 倍と可換なので V 全体で T=cI。
最後に y∈R に対し β y g(y)=g(g(y²))∈D。特に t∈D では β²t²∈D、偏極により 2β²t g(x)∈D。差の式の左辺も D に入るので 2β²xt+2βt g(x)∈D。正整数 N を N/β が整数となるように取ると、後項の N 倍は D に入る。従って 2Nβ²xt∈D。t=c≠0 を固定し x を動かせば D=R。よって g(x)=βx。
【検算】元に戻した零解と傾き b/(ak) の直線をそれぞれ原式全体に代入し恒等的に成立することを確認した。

## 偶数乗の平行移動 (EvenShift)

対象は f(P+a f(Q)^n)=f(P)+b f(k Q^n)。P,Q は独立な奇数次一変数多項式、a,b,k は非零有理数、n は正の偶数。実装は n≤16、Q の次数≤32、項数≤16、左引数33項以下。正の無理根が必要な場合は判定を見送る。差の全項を照合し、既存の根専用 classify_range と verify_solution を通す。テスト: even_shift_checks、tactic_even_shift。
独立な一変数奇数次多項式はそれぞれ全射なので変数を取り直す。
a={a}, b={b}, k={k}, n={n} とすると f(x+a f(y)^n)=f(x)+b f(k y^n)。以下、零関数でないとする。

D を a f(y)^n 全体で生成される非自明な加法群とする。平行移動の合成・逆から、t∈D に対し f(x+t)=f(x)+T(t) となる加法写像 T:D→R がある。特に T(a f(y)^n)=b f(k y^n)。
もし非零周期 p があれば、y と y+p で比較して f(k(y+p)^n)=f(k y^n)。引数の差は奇数次多項式で全射だから、任意の t∈D を差に取れて T(t)=0。すると f は k y^n が走る半直線上で零。周期 p で全点をそこに移せるので矛盾。従って T は単射である。

±y の比較で f(y)^n=f(−y)^n。非零 t∈D を固定し y+t に同じ関係を使うと (f(y)+T(t))²=(f(−y)−T(t))²（n は偶数）。元の平方の等式を引けば f は奇関数。特に f|D=T。
そこで T(h(u))=b f(u) で h:R→D を定義できる。実際 h(k y^n)=a f(y)^n であり、残る半直線は奇性で補える。単射性から h も奇関数。b の正の分母を m とすると、t∈mD に対して bt∈D なので h(u+t)=h(u)+bt。

D は稠密である。そうでなければ D=dZ (d>0) となる（正元の下限が零なら整数倍で稠密、正なら差を取ると下限が最小元）。k と同符号の e=±md を取り、k y₁^n=e, k y₂^n=2e とする。h(e)=be, h(2e)=2be より (f(y₂)/f(y₁))^n=2。一方 b f(yᵢ)∈T(D)=T(d)Z なのでこの比は有理数で矛盾（素因数 2 の指数を比較）。

正の u に対し h(u) は ak と同符号か零。正の t∈mD で h(t)=bt だから b も ak と同符号。従って h(u)/b は u と同符号か零。任意の u を mD の点 r<u<s で挟み、u−r と u−s に適用すると r≤h(u)/b≤s。稠密性から h(u)=bu。よって D=R で f は加法的、a f(y)^n=bk y^n。
c=f(1) とすれば f(y)²=c²y²。y+1 でも比較して f(y)=cy（c≠0）。従って c^n=bk/a を満たす実数が非零の傾きの候補のすべて。右辺が負なら候補なし、正なら有理数の正根を厳密に確認した場合だけこの規則を使い、その正負を列挙する。
【検算】零関数および列挙した直線を原式全体に代入し恒等的に成立することを確認した。

## 半直線上の移動量と増分の商 (RayQuotient)

対象は f(h P^n + a f(k Q^n)) = h P^(n−1) f(P) + b f(Q)^n。
P,Q は異なる変数の一変数奇数次多項式、h>0、a,k,b は非零有理数、n は正の偶数。
展開量制限：左引数・右辺各65項、P,Q 各12項・24次、n≤12。
n>2 で ak/b が正なら正の (n−2) 乗根が有理数と厳密に確認できた場合だけ使う。
根専用 classify_range で差の全項を照合し、通常の直線族は verify_solution も通す。
原点の値が異なる族は RangeForm に記録し、以下の必要十分性で検証する。
テスト：ray_quotient_checks, tactic_ray_quotient_outside_corpus。

独立な奇数次一変数多項式はそれぞれ全射なので変数を取り直す。係数を上記の通りとして
f(h x^n+a f(k y^n))=h x^(n−1) f(x)+b f(y)^n。
x と −x の比較から f は原点以外で奇。c=f(0), L=k/h, F(t)=f(t+ac)−b c^n とおく。
y=0 より F(h x^n)=h x^(n−1) f(x)。従って F(0)=0。s=h y^n>0 とすると、任意の t≥0 で
F(t+D(s))=F(t)+B(s),  D(s)=a(f(Ls)−c),  B(s)=(b/h) F(s)^n/s^(n−1)−b c^n。
すべての D(s) が零なら f は正の半直線で定数（L<0 なら奇性を使う）。すると F(t) も十分大きな t で定数。一方 F(h x^n)=h x^(n−1) f(x) よりその正半直線の定数は零で、c も零。

そうでなければ d=|D(s₀)|>0 を一つ取る。負の移動なら始点を t+d として逆に読み、ある E で F(t+d)=F(t)+E (t≥0)。
十分大きい固定した s について δ と |L|δ が共に d の正整数倍となる δ>0 を選べる（L は非零有理数）。j=0,1,… として F(s+jδ) は j の一次式（定数を含む）。f(|L|(s+jδ))=F(|L|(s+jδ)−ac)+b c^n も同様だから、奇性より D(s+jδ) も一次式。
D の隣接する三項では両端の和が中央の二倍なので B も同じ関係を満たす。実際、二回ずつの移動を十分大きい同じ始点から行い、途中の引数を非負に保てばよい。ゆえに B(s+jδ) も j の一次式。
よって (F(s)+jδE/d)^n=(h/b)(B(s+jδ)+b c^n)(s+jδ)^(n−1) は無限個の j で成立する多項式恒等式。j=−s/δ を代入して F(s)=sE/d。d による移動で全 s≥0 に戻せる。従って m=E/d として f(x)=mx (x≠0)。

【検算】y≠0 と y=0 のそれぞれで十分大きい x を入れれば ak m²=b m^n, amc=b c^n が必要。前者から m=0 または m^(n−2)=ak/b。c=0 ならこれだけで原式が恒等的に成立する。
c≠0 なら m≠0, c^(n−1)=m^(n−1)/k。ac<0 では y=0, h x^n=−ac で左辺 c に対して右辺零となり不可。ac>0 なら amk>0 でもあり、左辺の引数は y=0 でも y≠0 でも常に正。従って上の二等式により原式は成立する。

### ImagePivot：像上の逆写像を二つの平行移動で決める

根専用分類。変数交換・両辺差の非零定数倍を許す。a,k は非零有理数。
U,V の各単項式に許す原子は x,y,f(x),f(y) のみ、各指数は24以下。両多項式は
5本の切断で消滅することと f(x) 因子を別々に検査する。正の k/a の平方根が
有理数でない場合は本戦術を使わない。テストは image_pivot_checks と
tactic_image_pivot_outside_corpus。証明は次の通り。

t=1/k とおく。原式は
f(a f(x)(f(x)+f(y))+U)=k x f(x)+f(kxy)+V。
U,V は x,y,f(x),f(y) の多項式で、各項に f(x) を含み、x=0,t,−t または y=0,t なら消える（展開で照合）。
c=f(0) とおく。y=0 より f(a f(x)(f(x)+c))=k x f(x)+c。よって非零の同じ値を取る入力は一致する。もし c≠0 なら x=0 より f(a c(c+f(y)))=c=f(0)、従って全ての y で f(y)=−c となり矛盾。ゆえに c=0。
非零の零点 x があれば U=V=0 で f(kxy)=0 となり零関数。以下は単射で d=f(t)≠0。y=t, x=−t とすると f(a f(−t)(f(−t)+d))=0 より f(−t)=−d。
x=t では f(ad(d+f(y)))=d+f(y)。ここで y を −y に替え、x=−t の式 f(ad(d−f(y)))=d+f(−y) と比べると、単射より f は奇関数。像 S は d の加算で閉じ、奇性で減算でも閉じる。従って d+S=S で、全ての u∈S について f(ad u)=u。u=f(x) として単射より x=ad f(x)。特に t=ad²。よって f(x)=m x, m²=k/a。
【検算】零関数は成立。非零候補は指定の平方条件により主項が消え、残りは mU=V。各候補について f(x)=mx, f(y)=my を代入し全係数が一致するものだけを結論に含めた。

### SquareCommute：平方増分を加える順序の交換

根専用分類。b,k は非零有理数、L は1以上の有理数、X,Y は異なる変数の
奇数次多項式。全式を照合し、非零候補は L=1 のときだけ許す。
テストは square_commute_checks と tactic_square_commute_outside_corpus。

独立な奇数次一変数多項式は全射なので各々を X,Y と置く。L≥1 として
f(bXf(X)+(b²/k)f(X)f(Y))=Lb f(X)²+f(kXY)。
x=kX, y=kY, g(x)=b f(x/k) により P(x,y): g(g(x)(x+g(y)))=L g(x)²+g(xy)。
c=g(0) とする。P(−c,0) より g(−c)=0。もし非零の零点 r があれば P(r,y) より g(ry)=c で定数、従って零関数。以下は非零解だから c=0 で零点は 0 のみ。
g(u)=g(v), u≠0 なら P(z,u),P(z,v) より λ=v/u として全ての z で g(λz)=g(z)。y≠0, x=−g(y) とすると P(x,y) の左辺は 0 で、P(λx,y) でも右辺が同じ。従って g(x)(λx+g(y))=0 で λ=1。ゆえに単射。
d=g(1) とおく。P(x,0) は g(xg(x))=Lg(x)² を与え、特に g(d)=Ld²。x≠0 で P(1,xg(x)) と P(x,d/x) の右辺が共に Ld²+Lg(x)² だから
d(1+Lg(x)²)=g(x)(x+g(d/x))。
x=d で 0=1−2Ld²+L³d⁴=(1−Ld²)²+L²(L−1)d⁴。したがって L=1, d²=1 が必要。
u=g(x), v=g(d/x) とすると v=d/u+du−x。同じ式で x を d/x に替えれば u=d/v+dv−d/x、ゆえに 1/v=du−v+1/x=x+1/x−d/u。両式を掛けて分母を払うと (u−dx)((ux−d)²+u²)=0。第2因子は正で g(x)=dx。
【検算】零関数は常に成立。L=1 のとき g(x)=±x はどちらも両辺が x²±xy。よって f(X)=±(k/b)X。

### 逆数点での対角合成 (reciprocal)

検証核 reciprocal_checks、探索 tactic_reciprocal_outside_corpus。
非零有理数 a,b,k と有理数 u,d に対して、
f(u+k(f(X)+d)(f(Y)+d))+d=a(X−u)(f(Y)+d)+b(Y−u)(f(X)+d)。
(X,Y) は独立な奇数次一変数多項式。正の (a+b)/k が有理数の平方でない場合は列挙を保留する。
それぞれ別の変数の奇数次多項式は全射なので、その値 X,Y は独立に動く。
G(t)=f(t+u)+d, x=X−u, y=Y−u とおくと
G(kG(x)G(y))=a xG(y)+b yG(x)。以下 G が零関数でないとする。
a≠b なら交換して引くと xG(y)=yG(x) だから G(x)=xG(1)。
a=b なら s=2a≠0, g(t)=G(t/s), c=ks とおく。
P(x,y): g(cg(x)g(y))=(xg(y)+yg(x))/2。
対角で g(cg(x)²)=xg(x)。特に x=0 で零点が存在する。零点 z を P(z,y) に代入すれば g(0)=zg(y)/2。z≠0 なら定数で零点を持ち矛盾。従って零点は 0 のみ。
非零 x に対して h(x)=x/g(x) と定義する。非零 x,y では P の左辺が非零だから h(x)+h(y)≠0 で
h(cg(x)g(y))=2c/(h(x)+h(y))。
ここで T(x)=cg(x)² とすると h(T(x))=c/h(x)。対角式より g(T(x))g(T(1/x))=g(x)g(1/x)。
従って上式を (x,1/x) と (T(x),T(1/x)) で比較し、r=h(x), t=h(1/x) と書けば
r+t=c/r+c/t。r+t≠0 なので rt=c。つまり g(x)g(1/x)=1/c。
そこで z=cg(x)g(y) なら 1/z=cg(1/x)g(1/y)。p=h(x), q=h(y) として
c=h(z)h(1/z)=[2c/(p+q)]·[2c/(c/p+c/q)]。整理して (p−q)²=0。
よって h は一定、g(0)=0 と合わせて G も原点を通る直線となる。
【検算】G(x)=mx を代入すると m(km²−a−b)=0 が必要十分。従って f(t)=m(t−u)−d で列挙は尽くされる。

### グラフ上の双線形積と端点の交換 (graph_pair)

検証核 graph_pair_checks、探索 tactic_graph_pair_outside。
a,b,c ≠ 0、d(a²−b²)=0、(a²−d²,b²−d²)≠(0,0)。
G(t)=f(t+u)+h、各パラメータは有理数。正の平方根が無理数となる場合は分類を返さない。

独立な変数の奇数次多項式 X,Y はそれぞれ全射。G(t)=f(t+u)+h とおく。
x=X−u, y=Y−u とすれば
G(a xG(y)+b yG(x))=cxy+d G(x)G(y)。
よってグラフ上の点は積 (x,p)★(y,q)=(a xq+b py, cxy+d pq) で閉じる。
任意のグラフ上の点 A=(x,p), B=(y,q), C=(z,r), D=(w,s) を取る。Δ=xs−wp とすると
(A★B)★(C★D) と (D★B)★(C★A) の第1成分の差は展開して d(a²−b²)qrΔ=0。
従って関数の一価性から第2成分の差 cΔ[(a²−d²)qz−(b²−d²)yr] も 0。
もし Δ≠0 の A,D があれば、c≠0 なので角括弧は全ての B,C で 0。
A,D が平面の基底であり、角括弧は B,C の双線形形式なので平面全体で 0。
これは a²−d², b²−d² の少なくとも一方が非零であることに反する。
従って常に Δ=0。w=1 とすれば G(x)=mx, m=G(1)。
【検算】代入して (a+b−d)m²=c が必要十分。従って f(t)=m(t−u)−h で全て。

## ImageGroup: 積を引数に取る式と像のアフィン変換群（第20周A）
根の方程式専用の完全分類。局所的な等式や推測した候補から証明済み事実を作る規則ではない。
変数交換を許し、Y は y だけの奇数次多項式、U は x とその関数値だけの式、
V は x^(2n), f(x)^(2n), f(x^(2n)), x f(x) のいずれかの非零有理数倍（n≥1）。
非零有理数 b,d に対し、正規形で式全体が次と一致することを検査する。

    f(U(x)+b f(xY)) = V(x)+d x f(Y)

Y は実数全体を動く。S=f(R) とし、x≠0 に対して T_x:s↦V(x)+d x s は S を S の中へ写す。
この段階で逆写像を仮定しない。傾き −1 の写像は対合で、半群中の平行移動をこの対合で挟むと逆移動になる。
T_x に逆の傾きの写像を合成すれば平行移動なので、T_x の逆も得られる。
非自明な平行移動があれば全ての非零傾きで共役して任意の移動が得られ S=R。
なければ交換子は恒等であり全ての写像が傾き −1 の写像の固定点 c を固定する。
よって V(x)=c(1−dx) (x≠0)。c を中心とする任意倍率の相似が作用し、軌道は {c} とその補集合だけ。

S=R∖{c} を排除する。f(z)=f(w) なら Y=z/x,w/x で比較して f(z/x)=f(w/x) (x≠0)。
V が偶関数または定符号なら c=0、従って V は原点外で零。
x^(2n) 型では矛盾、f(x)^(2n) 型では像は有限、f(x^(2n)) 型では正半軸で零かつ上の比較から負半軸で一定。
V=k x f(x) なら原点外で f(x)=c(1/x−d)/k。c=0 なら像は有限、そうでなければ原点外の像だけで一点を除く全て。
すると f(0) が原点外でも実現されるため比較から定数。いずれも矛盾。

S が一点なら定数、全射なら x=1 で f(U(1)+bs)=V(1)+ds が全ての実数 s に成立。
よって f(t)=mt+h、m=0 または d/b。代入後の残差は m(U(x)+bh)+h−V(x)−dxh。
各 m で x の有理値での評価または x の各係数から非零な高々二次の必要条件一つの実根を有理演算で列挙できる場合だけ使用。
候補を残差の x に関する恒等性で絞る。試した有限点での一致だけでは採用しない。
さらに既存の verify_solution を通す。式サイズ・次数・切片条件は適用範囲の制限であり、認識できなければ通常探索に戻る。
テスト: image_group_range_and_guards、tactic_image_group_outside。

### 半直線上の混合差分による分類（RangeForm::RayDifference）

- 根の等式だけを対象に、変数交換・等式の定数倍・移項を許し、全項を照合する。
  各 x≠0 で f(a x² + U(t)) = a x f(x) + V(t) を全 t について得る。
  a>0, b,d≠0 は有理数。Z=t f(t), f(t), f(t)², f(t²) に対し
  (U,V)=(b Z,d Z)、または (b t f(t), d f(a t²))。
  t は y に関する奇数次（最高次係数が非零単項式）の多項式。f(t²) の型は
  正係数の x,y の偶数乗単項式（y の指数は正）を直接使う。
  Z=t f(t) で出力も比例する場合には元の x=0 で t=0 が取れることも検査。
- g(x)=xf(x), u=U(0), v=V(0)。t=0 で f(a x²+u)=a g(x)+v。
  従って ΔV=mΔU, m=d/b（異なる出力の型では m=ad/b）。
  H=〈ΔU〉は f(z)−mz の (u,∞) での周期群の部分群。生成元の正方向を先に
  まとめて移動すれば、始終点が半直線内ならよい。H=0 では g=0 または
  正側で絶対値一定となり、上の式と原点から零関数だけ。
- H≠0 なら大きい引数で LΔf∈H となる定数 L≠0 と整数 N≠0 で NH·H⊂H を得る。
  Z=f(t)² では U の二方向 h,k∈H の混合差分は 2bm²hk、一次差分の差は
  2bmhΔf。他の型では bΔg または abΔg が H に属し、g の混合差分が 2mhk。
  L は g 型なら b/a、残りは b。分母を払って N を得るので H の可除性は不要。
  0≠h∈NH を取る。LaΔg∈H の両引数を h 移動して差を取ると
  Lah(mΔx+Δf)∈H。hLΔf∈H なので分母を払って Δx の固定非零倍が H に入り H=R。
  f(z)−mz が半直線上で定数となり、t=0 の式を再使用するとその定数は 0、
  全 x≠0 で f(x)=mx。元の式の引数が 0 にならない場合だけ原点の例外が可能。
  Z=f(t)² で b>0 なら f(0) は任意、Z=f(t²) で d>0 なら b f(0)≥0、
  それ以外は 0。多項式解は別に verify_solution を通す。
- tests: ray_difference_slices_and_guards, tactic_ray_difference_outside。
  Z=f(t) で t が x に依存しないときは既存の LinearRay を優先して適用対象外とする。

## 第22周A：像と移動の二つの群からアフィン性を得る

どちらも根の方程式全体での照合（変数交換、移項、非零定数倍を許す）に限る。
全候補を verify_solution でも検算。必要な平方根が有理数で表現できない場合や
切片の絞り込みに失敗した場合は、解を落として確定せず不適用とする。
テストは pencil_and_inverse_guards と tactic_pencil_and_inverse_outside。

### ImagePencil

    f(U(x)+W(x) f(Y)) = V(x)+d x f(Y), W(x) = p x + r f(x)

d≠0, (p,r)≠(0,0)。Y は y の奇数次多項式。U,V は ImageGroup と同じ範囲、
またはともに f(x) の非零定数倍。U の全項に y がないこと、両辺の Y の一致も必要。
ImageGroup と同じ群の議論（逆写像の構成、平行移動または共通固定点）で、
非定数なら S=f(R) は全体か一点 c を除く全体。後者では V(x)=c(1−dx) (x≠0)。

各 x≠0 で右辺は変化するので W(x)≠0。U(x)+W(x)S 上で f は傾き dx/W(x)
のアフィン関数。二つの定義域の共通部分は高々二点を除く実数全体で、同一直線 mt+h。
一点欠ける場合を排除する。V が偶関数または定符号なら c=0 で V は原点外で零となり、
x, f(x) の偶数乗または f(x の偶数乗) の非零倍では m≠0 と矛盾。
V が x f(x) の非零倍なら二次係数で矛盾。U,V がともに f(x) の非零倍なら
c≠0 で f は原点外で非零切片の直線。全域で直線なら全射なので 0 が必ず例外点。
よって U(x)+cW(x)=0 (x≠0) だが W(x)=dx/m、U の切片は非零で矛盾。

従って非定数なら全域で直線、m(p+rm)=d, mrh=0。定数の m=0 も加え、
m(U(x)+W(x)h)+h−V(x)=0 の恒等性が必要十分。mr≠0 なら h=0 を検査。
他では mrh² が消えるので ImageGroup と同じ切片列挙において bh を pxh に変更する。

### Polarized

    f(P(x,y)+a x(f(x)−h)) = f(P(x,y))+c x²

ac≠0。P は y について奇数次の多項式で最高次係数は x の単項式。
従って x≠0 なら P は全射で、g=f−h に対し g(t+a xg(x))=g(t)+c x²。
x=0 でも自明。定差移動の加法群 D から増分 F:D→R は準同型。
c x² の差が全て取れるので全射。周期 u があれば g(u)=g(2u) なので
4cu²=2cu²、ゆえに u=0 で単射。D=R を仮定しない。
H(t)=F⁻¹(ct)/a は加法的、H(x²)=xg(x)。非零 u∈D で g(2u)=2g(u)
だから g(0)=0。2H(xu)=H((x+u)²)−H(x²)−H(u²)=xF(u)+ug(x)
より g は加法的。同じ偏極を全 u で行い m=g(1) とおくと
2H(t)=mt+g(t), δ=g−m id は加法的かつ Leibniz 則を満たす。
g(aH(t))=ct と有理線形性から g(H(t))=ct/a。t=1 で m²=c/a、
展開して δ∘δ=−3mδ。t² に適用して 2δ(t)²=0、よって g(t)=mt。
逆も直接代入。c/a<0 なら解なし。連続性・可測性等の仮定なし。

## 第23周A：代数的倍率分解（存在専用）

K を実代数的数体、L=log(K の正元) とする。K の正元は積・逆数・正の
整数乗根で閉じるから L は可算な有理ベクトル空間。L の基底を R の
ハメル基底に延長し、L 上で恒等な任意の有理線形写像 A:R→L をとる。
非零 t に対し a(t)=exp(A(log|t|))、a(0)=1。
P(t)=sgn(t)a(t)、R(t)=t/a(t) とし sgn(0)=0 とする。
P,R はいずれも零を零に写す乗法写像。a 自体の乗法性は非零上でのみ使う。
P は K を固定し、R は正の K の元を 1 に写し R∘R=R である。
補った基底元を独立に 0 と log 2 に写し分けるだけで連続体濃度を超える
異なる写像が得られ、非零定数倍でも区分多項式で尽くせない。

verify_arbitrary の全域専用 FieldMap は有理数 k≠0 に対して以下を検証する。
式の差を内側から計算し、変換の前提を一度でも満たさなければ不受理。
どちらも変換後の形式多項式が零のときだけ受理。有限次数の上限は探索の
制限であり、実数の正則性や超越数の独立性に依存しない。

- f=kP。各引数が零または x^i y^j H(P(x),P(y)) なら H の値が K に
  属するため P を適用して P(x)^i P(y)^j H(P(x),P(y))。係数混在・
  H=0 もよい。P を一般の和には分配しない。従来の LogMap では
  射影先が体になるとは限らないため、引数の和をこの方法では扱えない。
- f=kR。x=r a, y=s b、a=a(x), b=a(y) と書けば r=R(x), s=R(y)。
  引数が零または r^i s^j H(a,b) で H の非零係数が同符号なら、
  a,b は正の代数的数なので H は非零で符号一定、R の値はその符号を
  r^i s^j に掛けたもの。r,s が零でも可。異符号の相殺を無視してはならない。

探索は従来の証明がないときだけ、分子・分母の絶対値が 4 以下の既約な
非零有理数を試す。受理しても special_exist であり完全分類ではない。
テスト：field_map_retraction_and_homogeneous_residual_guards と
tactic_field_map_outside。負テストの有理数での独立な評価では、
P(t)=t、R(t)=sgn(t) を使う。

### RayDifference の定数項（表示のみ）

U=b g, V=d f(a t²) のときは t=0 の式から、t≠0 で V(t)=mU(t)+d²c、
V(0)=dc を得る。差を取るパラメータは非零に限り、基準は 1 とする。
H=0 なら非零上で g=K 一定なので K/(ax²)=aK+dc から K=c=0。
H≠0 の混合差分は十分大きな点だけを用いるため従来の推論が成り立つ。
最後に元の t=0 の式を使い dc=0 を得る。ray_difference_output_nonzero_base
で d≠1 の正負の係数および変数交換を検査。分類・探索の既存判定は変更しない。

## 第24周A：積の二色分解（LogCone、存在専用）

非零の有理数倍や乗法が関数の引数に現れる方程式で、符号と色ごとに傾きを選ぶ。
正の有理数の対数上で消える任意の Q 線形写像 L:R→Q を取り、非零 t の色を
[L(log|t|)>0] とする。f(0)=0、f(t)=r[sign(t),colour(t)] t。
各半軸で色による傾きが共に等しい場合は拒否する。対数の指定部分の生成空間は可算。
その基底を実数のハメル基底に延長し、追加元で独立に ±1 を指定できるので、
異なる選択から異なる関数が得られ、有限区分多項式の濃度を超える。

検証核 cone.rs では正負零の9組と、x,y,xy の色の6組（異色なら積は両方を調べ、
同色なら積も同色）を網羅する。零因子は初めに代入する。各変数を符号付きの絶対値
に置き換え、内側の f から、引数が零なら零、絶対値変数に関する同符号係数の
多項式ならその符号を利用する。色が必要なときは非零有理単項式だけを許し、
共通次数の xy の累乗と余りの累乗が同色か、一方だけなら確定できる。確定不能な場合は
証明を返さない。全通りで形式多項式の差が零のときだけ存在が認められる。
例として r=(1,-1,1,-1) のとき任意の非零有理 a に対し
f(a x f(y)+a y f(x))=a xy+a f(x)f(y)。異色なら両辺零、同色なら積も同色なので成立。
他の解がないとは主張しない。
テスト: log_cone_only_verified_colours_and_slopes, tactic_log_cone_outside。

ImagePencil の表示: f(Y)=mY+h のとき右辺の dx f(Y) には dxh も残る。
検証側の intercepts は従来からこの項を差し引いている。表示のみを揃えた。
テスト: image_pencil_intercept_output。

## 第25周A：付値の層（Valuation、存在専用）

有理数上自明な付値 v:R→Q∪{∞}（加法表記、v(0)=∞）を使い、負、零、
正（∞を含む）の三つの層ごとに有理係数の一次式または定数を適用する。
少なくとも二つの式が異なることを要求する。探索では傾き 0,±1,±2 と
切片 0,±1 から二式を選んで全ての非自明な二分割を試す。核は候補の由来、
問題番号、解の推測や有限点での一致を信用しない。

実数体の超越基底の各元に −1,0,1 のいずれかを独立に指定する。多項式の
最小重みは、最低次部分同士の積が整域上で非零であることから積で加法的。
和で最小値以上なので有理関数体に付値を定める。付値延長定理をこの体の
代数拡大 R に使う。非零代数元に対する最小多項式の各項の最小付値は重複
するので値は有理数。超越基底は連続体濃度で、異なる二式は超越数上で
一致しない。各基底元でこの二式を独立に選べるので連続体濃度を超える解
があり、有限区分多項式では尽くせない。選択公理を使う存在証明である。

検証核 valuation.rs: 両辺の差をとり、変数が零の場合を明示的に代入。
非零変数の付値を u,v とする。f の内側から形式多項式を計算し、引数の
各単項式の各変数の次数が2以下の場合に限る。付値は i u+j v なので項同士
および零との大小は座標軸または |v/u|=1/2,1,2 でのみ入れ替わる。
原点・各半直線・開扇形の代表で符号を尽くす（実入力の標本検査ではない）。
最小重みが同点なら和の付値上昇（∞も含む）を許し、可能な全層で同じ
一次式でなければ棄却。引数が形式的に零なら最後の切片。全場合で差が
形式的に零の場合のみ受理。全解決の葉を閉じる根拠にはしない。

効く族の例:
* D(t)=f(t)-t と置き D(x(ay+bf(y)))=D(xy)（a,b は有理、a+b≠0）。
  D(t)=1[v(t)<0] なら y の付値が負のときも (a+b)y が摂動項 b より
  真に小さい付値を持つ。従って引数の付値は保存される。
* f(k(x-f(x))(y-f(y))+P(f(x),f(y)))=P(f(x),f(y))。k は非零有理数、
  P は有理係数、定数項零。付値環上で恒等、外で零とする。両変数が外
  なら左辺は零、少なくとも一方が環内なら引数は環内。核の次数制限あり。

テスト: valuation_checks_ties_intercepts_and_domain、tactic_valuation_outside。

## FieldLift：一次式を引いた残差の乗法性

全域の候補 f(t)=mt+h+sG(t-c)（s≠0）で、G は FieldMap の倍率 1 の
射影型または残差型。左右差の変数を X+c, Y+c に取り直し、f を内側から
逐次置換して得た恒等式を、核の verify_field で再検査する。G の加法性は
使わない。非零倍率・一次式の加算・入力の平行移動は可逆なので、異なる
ハメル基底上の選択から得る異なる解の個数は減らない。部分区間との混在、
倍率 0、構文上限を超える展開は拒否。証明は存在のみで全解を主張しない。

例：D(t)=f(t)-mt-h とすると、非零有理数 k について
s D(c+k(x-c)(y-c))=λ D(x)D(y) は λ=k（射影型）、λ=sgn(k)
（残差型）で成立。積が零のときも成立する。
探索は m=0,±1,±2、h,c=0,±1、s=±1,±2 の有限部分。
テスト：field_lift_checks_center_trend_and_domain、tactic_field_lift_outside。

## 第27周：実符号と付値の直積（SignedLayer、存在専用）

任意の Q 上自明な加法表記の付値 v:R→Q∪{∞} と、v(t) の負・零・正
（∞を含む）の三層の各行 [p,n,b] を使う。t≥0 なら pt+b、t<0 なら
nt+b。異なる二行を必要とする。通常の大小と付値は独立に扱う。
超越基底上の重みを指定した最小重み付値は、最低次部分の積が消えず、
商体と代数拡大へ延長できる（付値延長定理）。重みは −1,0,1 を選べ、
各元の絶対値かその負で異なる二行の選択を復元できる。従って有限区分多項式
を超える解を与える。全解の分類には使わない。

内側から順に係数の符号で引数の符号を過大近似し、付値は最小項が同点なら
全上位層も含める。全候補で同じ一次式の時のみ置換する。各引数で個別次数
≤2 を確認して既存の付値比較の全領域を使う。各領域での代入結果を
有理係数多項式として検証する。等号成立が上の過大近似では確定できない時は
棄却する。探索は小整数の傾き・切片に限定し、絶対値型には小素数 2,3,5
の倍率も試す。範囲外に解がないとは主張しない。

### 積の等値類と零点（fibers）

非零有理数 a,b,d,k,l と奇数 p（1〜31）に対し
`f(x^p(a x+b f(y))) = V(x)+f(d x^p y)` を扱う。V は
`k x^n`, `k f(l x^n)^j`, `k x^p f(x)` のいずれか（n,j は1〜32）。
変数交換、移項、全体の非零定数倍を許す。係数、項数、冪、引数を
検証核で式全体に対して照合する。以下の議論に連続性は不要。

非定数なら f(u)=f(v) は任意の r=d x^p に対し f(ru)=f(rv) を含意する。
よって c=f(0) の逆像は {0}。非零点同士の衝突は f(ht)=f(t) が全 t で
成り立つ倍率 h を与える。

* c=0 のとき V(x)=f(a x^(p+1))。任意の非零 y に対し x=−b f(y)/a は
  非零で左辺の引数を零にする。x を hx に換えても右辺は変わらない。
  よって再び左辺の引数は零で h=1。単射性と同時反転から f は奇関数。
  上の x で f(d x^p y)=−f(a x^(p+1)) だから f(y)=d y/b。
* c≠0 のとき y=0 で V(0)=V(−bc/a)=0、従って V は第三形に限る。
  非零の零点 z=−bc/a は同じ式より唯一。hz=z なので単射であり、
  x=z を代入して f(y)=c+d y/b。元の式に戻すと a=k=d が必要十分。

定数解は零以外になく、零と原点を通る直線は多項式として直接検算する。
切片自由のときは零と任意切片の族を検算する。偶数 p では全倍率への
伝播ができないため適用しない。テストは rules.rs と tactics.rs の fibers 項。

### Mirror：積による等値の伝播と像の反転

変数交換と等式全体の非零定数倍を許し、次の恒等式に対する根専用の分類とする。

    f(U(x)+b W(x) f(y)) = V(x) + f(dxy),    W(x) = f(x) または x

係数はすべて非零有理数。n,j は正の偶数、p,r,s,t は正の奇数。実装では各指数を 16 以下に制限する。

- V=k x^n：U=a x^j, a f(l x^j)、および W=f(x) の場合は U=a f(x)^j または a x^s f(x)^t。W=x, U=a f(x)^j は既存の RayComposition に譲る。
- V=k x^p f(x)^r：U=a f(l x^j)、および W=f(x) の場合は U=a x^j。

**必要性。** 定数解は後者の零関数のみ。非定数として c=f(0) と置く。f(u)=f(v) なら y=u,v を比較して任意の実数 z=dx で f(zu)=f(zv)。従って c の逆像は原点のみ。非零点どうしの衝突なら h=u/v は全域で f(hz)=f(z) を満たす。

x=0 から U(0)+bW(0)f(y)=0。W=f(x) なら非定数性から c=0。W=x で U に f が現れる場合も U(0)=0 より c=0。残る W=x, U=a x^j では V=k x^n。c≠0 なら a x^(j−1)=−bc を満たす非零 x で y=0 とすると V(x)=0 となり矛盾。よって常に c=0、非零点では f(x)≠0、y=0 より f(U)=V。

どの型でも U(hx) は U(x) に h の整数冪を掛けたものだから V(hx)=V(x)。後者の V では U は偶関数なので f が奇関数、h^p=1 より単射。前者の V では h^n=1 より衝突は ± のみで、単射でないなら全域で偶関数。単射なら U(−x)=U(x)。U に f(x) の冪が含まれるなら |f(−x)|=|f(x)|、従って奇関数。それ以外は (x,y) と (−x,−y) で W(x)f(y)=W(−x)f(−y) なので f(−y)/f(y) が非零 y で一定、単射性から −1。

**奇関数・単射の場合。** S=f(ℝ)、A=U(1/d), H=bW(1/d)≠0, B=V(1/d)。x=1/d に固定して f(A+Hz)=B+z (z∈S)。S+B⊂S と原点対称性から S−B⊂S。−B を代入して A=HB、さらに z−B を代入して f(Hz)=z。z=f(y) と単射性から f(y)=y/H。傾き m は W=x なら d/b、W=f(x) なら m²=d/b。

**偶関数の場合。** 非零 x,y で x と −x を比較する。U が奇関数なら W=f(x)、U が偶関数で W=x の場合も左辺引数の絶対値が等しくならず矛盾。従って W=f(x) かつ U は偶関数。S は k の符号の半直線を含む。上と同じ固定式にその半直線を代入すると、偶性から十分大きい |z| で f(z)=m|z|+c₁、m≠0 で符号は k と同じ。十分大きい正の x 上で U(x) は次数 2 以上の多項式。非零 y を固定すると U(x)+b f(x)f(y) も U(x) と同じ符号 ε に落ち着く。y=0 の式との差は
m ε b(mx+c₁) f(y)=m |d| x |y|+c₁。x の係数比較から f(y) は |y| の定数倍で、遠方の式と比較して f(y)=m|y|、c₁=0。連続性などを仮定していない。

**逆と検査。** 直線は恒等代入で検査。絶対値型では U=u|x|^j なので y=0 と |y|→∞ から j=n, m|u|=k, m²=|d/b|。残る条件は絶対値の三角不等式が等号となること、すなわち u と b が同符号であること。これで十分であり、さらに verify_piecewise で再検査する。必要な平方根を有理数として正確に表せない場合や検査不能ならこの規則で結論を出さない。検証核テスト mirror_requires_exact_product_and_parity、問題集外テスト tactic_mirror_scaled_products_even_odd_and_swaps。

### 移動部分群の偏極 (ShiftPolar)

根等式 f(P+a f(x²))=f(P)+x f(x)（非零有理数 a）。
P は定数項なしの二変数多項式で、y について奇数次、最高次係数は単項式 b x^m (b≠0)。
変数交換も許す。定数項なしは P(0,0)=0 を保証するためで、例えば P=xy+1 だと
原点で 1、他で 0 という解も許すので省けない。閉包を仮定せず以下の通り導く。

【移動部分群の偏極】必要なら変数を交換し g=a·f とおく。x≠0 で残りの多項式は他方の変数について奇数次で全射なので
  g(t+g(x²))=g(t)+x g(x)  (t∈ℝ, x≠0)。
x と −x を比べると原点以外で奇関数。非零の移動量 h=g(x²) があれば t=0,−h から g(0)=0。なければ原点以外で g=0、原式の両変数を 0 とすると g(g(0))=g(0) より g(0)=0。従って上式は x=0 でも成立。
H をすべての t で g(t+h)=g(t)+g(h) となる h の加法部分群とする。奇性より g(ℝ)⊂H、また G=g∘g として G(x²)=x g(x)。特に x g(x)∈H。x+h と x でのこの積の差から h∈H なら T=x g(h)+h g(x)∈H。
c=g(1) とすると G(1)=c。h=c として xc+c g(x)∈H、一方 x を 1、h を g(x) として G(x)+c g(x)∈H。差を取ると xc∈H。
G も H の移動について加法的である。G((x+h)²)−G((x−h)²)=2T より、h∈H かつ xh∈H なら 2G(xh)=T。特に 2G(h)=g(h)+ch。
c=0 のとき z∈g(H) なら g(z)=z/2。そこで x=z, h=g(z) とすると zh∈H、ゆえに 2G(zh)=z g(h)+h g(z)=z²/2。一方 zh=G(z²)∈g(H) なので 2G(zh)=zh/2=z²/4。従って g(H)=0、G=0 から g=0。
c≠0 なら H=ℝ。2G(x²)=g(x²)+cx² より D(x)=g(x)−cx は加法的で D(x²)=2xD(x)、偏極して積の微分則を満たす。2G(x)=g(x)+cx に代入し x=1 での式の x 倍を引けば 2D(D(x))+(4c−1)D(x)=0。x² での式から 2x 倍を引き 4D(x)²=0。従って g(x)=cx、G(1)=c より c=1。両候補とも原式に代入して成立する。

逆向き f(P+a x f(x))=f(P)+f(x²) では P の定数項を許す。

【移動部分群の逆偏極】必要なら変数を交換し g=a·f とおく。x=0 から g(0)=0。他方の変数について奇数次の多項式の全射性より
  g(t+x g(x))=g(t)+g(x²)  (t,x∈ℝ)。
H をすべての t で g(t+h)=g(t)+g(h) となる h の加法部分群、F=g|H とする。x g(x)∈H, F(x g(x))=g(x²)。特に正の引数での値は F(H) に属し、c=g(1)∈H, F(c)=c。
h∈H とすると (x+h)g(x+h) から x g(x) と h g(h) を引き T_x(h)=xF(h)+h g(x)∈H。x=1 のとき (1±h)² の差は 4h なので、両式の増分を引いて 2F(T_1(h))=4F(h)。よって S(h)=F(h)+ch は H に属し F(S(h))=2F(h)。
c≠0 の場合、T_c(h)−S(h)=(c−1)F(h)∈H。S(S(h))−3S(h)−(c−1)F(h)+2h=(c−1)(c−2)h∈H。また k=S(c)−2c=c(c−1) は F の核に入り、ck=S(k) も同様。よって (c−1)(c−2)T_x(c)−T_x(ck−2k)=c(c−1)(c−2)x∈H。c=1,2 の場合も S から F(H)⊂H、正の x で T_x(c)−c g(x)=cx∈H。いずれも H=ℝ。
このとき F は加法的で 2F(xy)=F(xF(y)+yF(x))（平方の式を偏極）。F(u)=0 なら F(uF(x))=2F(ux)。従って F(uS(x))=2F(ux)+F(ucx) である一方、2F(uS(x))=F(uF(S(x)))=2F(uF(x))=4F(ux)。ゆえに F(ucx)=0。c≠0 で F は非零だから u=0。単射性と F(xF(x))=F(x²) より F(x)=x。
c=0 の場合、F(H)⊂H で F²=2F（² は合成）。F(H) に非零 z があれば、任意の w∈F(H) で 2w²=wF(w)∈H。正の x では w=z+g(x), z, g(x) を使い 4z g(x)∈H、4T_x(z) から 8zx∈H。従って H=ℝ。
すると ℝ=U⊕V（U=ker F, V=F(ℝ)、x の V 成分は F(x)/2）。F(xF(x))=F(x²) より U,V の元の平方はいずれも U に属し、偏極により U は積に閉じる。正の v∈V を取り √v=u+w (u∈U,w∈V) とすると (v−u²−w²)²=4u²w²。展開して 2v(u²+w²)∈U。さらに (u²+w²) は非零で U の元。U は体である：1∈U、非零 b∈U に対して 1/b=p+q (p∈U,q∈V) と書けば 1/b=2p+b(q²−p²)∈U。よって v∈U となり矛盾。従って F(H)=0 であり g は正の半直線上零、H に非零元があればその整数倍の移動で全域零、なければ x g(x)=0 より同じ。両候補は代入で成立。

### PowerShift と原点を除く EvenShift

変数交換を許す。a,b,k は非零有理数、n は 2〜16 の偶数。P は定数項のない
二変数多項式で y の次数が奇数、最高次係数が単項式 c x^j (c≠0)。
従って x≠0 では P が全実数を動く。制限は十分条件であり、次数上限は資源制約。

**PowerShift**: f(P+a f(k x^n)) = f(P)+b f(x)^n。
原点以外で零なら、P(0,y) が非定数の場合は 0,−a f(0) を避けて f(0)=0。
恒等零の場合だけ原点値 c≠0, b c^(n−1)=−1 も許す。区分関数として再検算する。
他の場合 g=a f, H=〈g(k x^n):x≠0〉とする。g(t+h)=g(t)+T(h) となる
非零加法写像 T:H→R がある（移動の合成・反転）。±x で g(x)²=g(−x)²、
x=0 でも自明。T(h)≠0 を選び x+h での平方の式を引けば奇性、T=g|H。
よって H は像全体で生成され G=g∘g も H に沿って加法的。
G(k x^n)=b a^(1−n) g(x)^n なので符号を調整すれば G は正半直線で非負、
負半直線で非正。H が離散 dZ なら g(d)=m d (m は非零整数)、G(d)=m² d。
k x^n が k と同符号の ±d と ±2d になる二点で g の値の比は有理数かつ
n 乗が 2 となり不可能。従って H は稠密（正元の下限が正なら最小正元がある）。
G|H は単調加法的だから整数倍比較で線形、各実数を H から両側近似すると
差の符号と移動式により全域で G(u)=λu、λ≠0。ゆえに g(x)²=Cx²。
h∈H 非零に対し x+h で展開して g(x)g(h)=Cxh、従って f(x)=m x。
代入条件は akm²=bm^n。必要な実根が有理数として正確に列挙できなければ
判定を返さず、任意傾きの場合も多項式の記号パラメータとして逆向きを検算する。

**EvenShift の拡張**: f(P+a f(x)^n)=f(P)+b f(k x^n) で P(0,y)=0, b≠−1。
原点以外で零なら x=0 で零関数。そうでなければ x≠0 での移動の生成群
D は非自明。非零周期 p があれば k((x+p)^n−x^n) は奇数次で全射、
x=0,−p を除いても欠落は高々二値。任意の非零 h∈D の正整数倍でこれらを
避けると増分 T(h)=0。よって開半直線上で零となり、周期で全域零となる矛盾。
これで T は単射、±x の比較で平方が一致し、上と同じく奇性。x=0 の移動式も
任意の基点で成立するので、既存の全域 EvenShift の定理を適用できる。
