# Optimal Two-Stage Linear Circuits on Trees and Reusable Instruction Libraries

**English** · [日本語](#木上の二段線形回路と再利用命令の共同最適化)

[Yuri Odagiri](https://orcid.org/0009-0001-2250-1784) · 27 December 2026 · [DOI 10.5281/zenodo.25686926](https://doi.org/10.5281/zenodo.25686926)

The [preprint and its LaTeX source](https://zenodo.org/records/25686926) are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Preprint v3.3 (PDF, 17 pages)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](FORMALIZATION.md) · [Proof audit](PROOF_AUDIT.md) · [Trace analysis](reuselab/README.md)

**Which partial sums should a linear circuit save?** For a class of binary matrices, the same circuit minimizes the number of values shared between rows and the number of gates needed to produce them. One packing of balls in a tree certifies both optima over every field.

Now run two programs on different inputs. A partial sum has to be computed afresh, but the instructions that produce it can be stored once. In the opening example of the [main paper](paper/main.pdf), doing **one more subtraction** brings the combined cost of arithmetic and code down from **28 to 23**. How should a compiler choose its programs and its library together?

**Lean 4 formalization (partial).** The [proof map](FORMALIZATION.md) identifies the conclusions proved for each of the main paper’s ten numbered results. For the two algorithms, Lean proves optimality and bounds the numbers of states and candidates. The paper gives the [running time analyses and reconstruction procedures](FORMALIZATION.md#scope-outside-the-formal-statements). The two supplements are outside the formalization.

Within this scope, no external theorem is assumed without proof. The [audit](checks/Verify.lean) covers **174 public theorems and lemmas in 46 modules** and their transitive dependencies. It reports no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## How one extra subtraction cuts the cost from 28 to 23

Consider two programs with different inputs. A needs the running totals after the first 3, 4, and 5 entries. B needs only the 3-term and 4-term sums of its own input. Each program saves one sum and can use at most one addition or subtraction per output after that.

A saves the sum of the first 4 entries. Subtracting the fourth entry gives the sum of the first 3. Adding the fifth to the saved sum gives the sum of the first 5. B has a choice.

- **Minimize arithmetic.** B saves the sum of the first 3 entries and adds the fourth when needed.
- **Reuse code.** B saves the sum of the first 4 entries, just as A does. Recovering the shorter sum takes an extra subtraction. Now all 9 instructions of B match the start of A, so both programs can call one shared definition.

In this example, **total cost = arithmetic gates + description tokens**. Each addition or subtraction executed counts as one gate. Writing any instruction costs one token, including a save, read, output, or call.

Each program starts with the first entry, saves once, then reads once and writes once per output. We count the shared definition only once.

| Plan | Gates (A + B) | Tokens | Total |
| --- | ---: | ---: | ---: |
| Minimize arithmetic | 5 + 3 = 8 | 12 + 8 = 20 | **28** |
| Reuse code | 5 + 4 = 9 | 9 in the definition + 2 calls + 3 left in A = 14 | **23** |

The description shrinks by 6 tokens and the arithmetic grows by 1 gate, saving **5 units** overall. [See both programs and the cost proof in Lean](MCCTheory/Reuse/Intro.lean).

## Main results

1. **One circuit attains both minima.** Take a binary matrix with an all-ones column whose column supports are pairwise nested or disjoint. Represent its rows as paths from a common root. A row allowed $g_i$ private gates and $e_i$ coefficient mismatches can use a saved path sum within distance $g_i+e_i$ of its endpoint. A packing of disjoint balls avoiding the root certifies the minimum number of shared values, and a subset certifies the minimum number of shared gates. The lower bounds allow arbitrary two-input linear gates and cancellation. Path sums and signed corrections attain them over every field.
2. **The best program can change when the library changes.** With fixed programs, we can estimate the maximum token savings within a factor of two by counting the distinct gaps between instructions that a library call could span. With a choice of programs, two entries can be useless individually yet enable a cheaper plan together. In fact, with unit-priced calls to independent instruction pairs and adjustable nonnegative plan costs, a finite menu can realize every monotone integer saving function on a finite library with $f(\varnothing)=0$.
3. **Selecting groups of entries can capture these joint savings.** Suppose each task can keep its full saving from any library within budget using at most *r* of its entries. Set a batch limit of at least *r* and add the best group that fits each round. With one slot per entry, we prove a sharp lower bound on the fraction of optimal savings this achieves.
4. **An exact algorithm can choose storage, computation, and the library together.** It optimizes over the plans generated by a finite set of rules with no cyclic dependencies. For a fixed task order, it tracks each library entry from its first possible use to its last. The peak number of entries tracked at once determines the exponential factor in the running time.

## Two optional supplements

The main paper is self-contained. The supplements follow a compressed matrix from its bit layout to the error in a matrix product.

- [Bit routing](routing/main.pdf) · [TeX](routing/main.tex). The same eleven instructions accept four repetitions of $(5,5)$ and of $(7,3)$ as field widths, yet fail on the midpoint $(6,4)$ repeated four times. A forest of transfers accounts for exactly 9,823,370 accepted layouts among the 15,380,929 positive eight-field layouts of total width 40 with each field capped at 32.
- [From routed records to operators](bridge/allocation.pdf) · [TeX](bridge/allocation.tex). With orthogonal transforms and disjoint tiles, squared Frobenius errors add exactly. How should a file distribute a global error budget when a representation incurs a header cost on its first use? This note gives a reference solver for the strip format.

## Lean proofs and verification

In [Theorem 3.5](MCCTheory/Circuit/Dual.lean), the same centers and witnesses for both minima work over every field. For Proposition 4.1, Lean [constructs local tables](MCCTheory/Tree/DPOffers.lean) satisfying the hypotheses of the [optimality proof](MCCTheory/Tree/DPCorrect.lean). For Theorem 7.1, it proves that a [library and task derivations](MCCTheory/Grammar/Joint.lean) attain the joint minimum.

Lean proves the [probability bound in Section 8](MCCTheory/Evidence/Policy.lean) for a fixed prefix-free code. Each policy requires independent observations in $[0,1]$ with a common mean. The specific tree encoding, the separate finite checks and the recorded traces are outside the Lean audit.

The repository pins Lean 4.37.1 and mathlib in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Run the following from the repository root.

~~~sh
lake build
lake env lean checks/Verify.lean
~~~

Equivalently, run `make lean`. The [verification file](checks/Verify.lean) prints each checked declaration's type and all axioms it depends on.

## Reproducing the checks

| Command | What it does |
| --- | --- |
| `make check` | Runs the finite checks with Python 3.10 or later and the standard library. Leave assertions enabled. |
| `make audit` | Runs `make check` and exhaustively enumerates bit-routing layouts using C++17. |
| `make paper` | Builds the preprint with `pdflatex` from TeX Live. |
| `make verify` | Runs `make lean`, `make audit`, and `make paper`. |
| `make figures` | Regenerates the plot using Matplotlib. |
| `make supplements` | Rebuilds both technical supplements. |

The following checks can also be run individually.

~~~sh
python3 -B treelab/test_tree.py
python3 -B circuitlab/audit_tree.py --check
python3 -B reuselab/replay.py
python3 -B reuselab/support.py
python3 -B reuselab/sweep.py
python3 -B reuselab/check_lemmas.py
~~~

- [treelab](treelab/README.md) recognizes tree matrices, solves the dynamic program, and generates and executes circuits. It compares 5,658 optima with exhaustive search.
- [circuitlab](circuitlab/README.md) checks all 37 nonisomorphic rooted trees with at most five edges over the two-element field. An independent relaxation of general circuit enumeration matches the tree construction at all 827 Pareto points.
- [reuselab](reuselab/README.md) replays recorded candidates for 15 matrices. It keeps results for every token cap from 1 to 46. Cap 17 was selected after inspecting the results. The implementation includes the dynamic program over sets of required names. The full grammar algorithm remains a theoretical result.

## Scope and limitations

For binary targets and outputs over the reals, the mismatch count equals the squared Frobenius error. The paper gives a counterexample to extending optimality to unrestricted real outputs.

Gate counts, slots for intermediate values, stored bytes, instruction tokens, and elapsed time measure different costs. The replay uses existing candidates and measures no execution times. Section 8 assumes independent, identically distributed tasks. The 15 recorded matrices alone cannot establish an improvement on unseen inputs.

Section 10 compares the results with prior work on triangular matrix rigidity, subtree packing and covering, fixed-stream token savings, coverage with pairs, and influence thresholds. The preprint has yet to undergo external peer review or a final assessment of novelty.

---

# 木上の二段線形回路と再利用命令の共同最適化

[English](#optimal-two-stage-linear-circuits-on-trees-and-reusable-instruction-libraries) · **日本語**

[Yuri Odagiri](https://orcid.org/0009-0001-2250-1784) · 2026年12月27日 · [DOI 10.5281/zenodo.25686926](https://doi.org/10.5281/zenodo.25686926)

[プレプリントと LaTeX ソース](https://zenodo.org/records/25686926) は [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) で公開している。

[Preprint v3.3（英語PDF・17ページ）](paper/main.pdf) · [LaTeX ソース](paper/main.tex) · [Lean 証明の対応表](FORMALIZATION.md) · [証明監査表](PROOF_AUDIT.md) · [命令列の再解析](reuselab/README.md)

**線形回路はどの部分和を保存すればよいか。** あるクラスの二値行列では、複数の行で共有する値の数と、それらの計算に必要なゲート数を、一つの回路で同時に最小化できる。木の上で互いに交わらない球を選ぶと、どの体でも通用する二つの最適性の証拠が得られる。

次に、別々の入力を受け取る二つのプログラムを考えよう。部分和は計算し直しても、その命令列は一度書けば両方で使える。[主論文](paper/main.pdf) の冒頭では、**引き算を1回増やす**と、計算と記述の合計費用が **28から23** に下がる。コンパイラはプログラムと共通ライブラリをどう組み合わせればよいのか。

**Lean 4 による部分形式化。** 主論文の番号付き10命題について、どの結論まで証明したかを[対応表](FORMALIZATION.md)に記した。二つのアルゴリズムについては最適性と状態数・候補数の上界を証明し、実行時間の解析と解の復元手順は[紙面で扱う](FORMALIZATION.md#scope-outside-the-formal-statements)。補遺2本は形式化の対象外である。

この範囲では、外部定理を未証明のまま仮定していない。[公理検査](checks/Verify.lean)では **46モジュールの公開定理・補題174件** について推移的な依存先までたどり、`propext`、`Classical.choice`、`Quot.sound` 以外の公理に依存しないことを確認した。

## 引き算を1回増やすと、なぜ費用が28から23に下がるのか

プログラム A と B は別々の入力を受け取る。A が求めるのは、先頭3項、4項、5項の和。B が求めるのは、先頭3項と4項の和だ。各プログラムは途中で一つだけ和を保存し、そこから各出力を加減算1回以内で求める。

A は先頭4項の和を保存する。そこから第4項を引けば先頭3項の和が、保存した和に第5項を足せば先頭5項の和が得られる。B には次の二つの選択肢がある。

- **計算を減らす。** B は先頭3項の和を保存し、必要なときに第4項を足す。
- **命令列を共有する。** B も先頭4項の和を保存する。先頭3項の和を求めるために引き算が1回増える。すると B の全9命令が A の冒頭と一致し、両方から一つの共通定義を呼び出せる。

この例では **合計費用＝ゲート数＋記述トークン数** とする。実行する加減算1回を1ゲート、書き記す命令一つを1トークンと数える。加減算、保存、読出し、出力、呼出しはどれも1命令だ。

各プログラムは先頭の値から始め、和を1回保存し、出力ごとに1回読み出して1回書く。共通定義はライブラリに一度だけ書く。

| 計画 | ゲート数（A + B） | 記述トークン数 | 合計 |
| --- | ---: | ---: | ---: |
| 計算を減らす | 5 + 3 = 8 | 12 + 8 = 20 | **28** |
| 命令列を共有する | 5 + 4 = 9 | 定義9 + 呼出し2 + A の残り3 = 14 | **23** |

記述が6トークン減り、計算が1ゲート増える。差し引き **5単位の節約** になる。[両プログラムの命令列と費用の Lean 証明](MCCTheory/Reuse/Intro.lean) で内訳を確認できる。

## 主な結果

1. **一つの回路で二つの最小値を達成する。** 全成分が1の列を持つ二値行列で、どの2列も、1が現れる行の集合が互いに素か包含関係にあるとする。各行は木の根から延びる道で表せる。行 $i$ に専用ゲート $g_i$ 個と係数の不一致 $e_i$ 個を許すなら、終点から距離 $g_i+e_i$ 以内にある頂点の部分和を利用できる。根を含まず互いに交わらない球の集まりで共有する値の数の最小性を、その部分集合で共有ゲート数の最小性を示せる。任意の2入力線形ゲートと打ち消しを許しても成立する下限を、どの体でも道に沿った部分和と加減算だけで達成する。
2. **ライブラリが変わると、最適なプログラムも変わり得る。** プログラムを固定すれば、呼出しでまとめられる命令の境目を重複なく数えることで、最大節約量を2倍以内の精度で見積もれる。プログラムも選べる場合は、単独では役に立たない二つの命令列がそろって初めて、費用を下げられることがある。さらに、各2命令の組を独立に1トークンで呼び出せ、各計画に非負の固定費を自由に設定できるとする。有限個の命令列の選び方に対し、 $f(\varnothing)=0$ を満たす任意の単調な整数値関数を、有限個の計画を切り替えて節約量として実現できる。
3. **命令列をまとめて選ぶと、組み合わせの効果を取り込める。** 予算内のどのライブラリでも、タスクごとに *r* 個以内の命令列を残せば、そのタスクの節約量を保てるとする。1枠に1命令列を登録し、一度に選べる個数の上限を *r* 以上に設定する。毎回その範囲で最も有利な組を追加すると、最適な節約量の何割まで保証できるかを、下限に達する例とともに示した。
4. **格納方法、計算手順、ライブラリを一緒に選んで厳密な最適解を求められる。** 互いの依存関係に循環がない有限個の規則で、プログラムの候補を組み立てる。タスクの順序を固定し、各命令列を最初に利用できるタスクから最後に利用できるタスクまで追跡する。同時に追跡する命令列の最大数が計算時間の指数部分を決める。

## 二つの技術補遺

主論文は単独で読める。補遺では、圧縮行列のビット配置から行列積の誤差までを扱う。

- [ビット配線](routing/main.pdf) · [TeX](routing/main.tex)。同じ11命令が、フィールド幅 $(5,5)$ を4回繰り返した配置にも $(7,3)$ を4回繰り返した配置にも使えるのに、中点の $(6,4)$ を4回繰り返すと使えない。各幅が1以上32以下で合計40の8フィールドの配置は15,380,929通り。転送を森で表すと、使える配置がちょうど9,823,370通りだと分かる。
- [ビット配線から線形作用素へ](bridge/allocation.pdf) · [TeX](bridge/allocation.tex)。直交変換を使いタイルが互いに重ならなければ、フロベニウス誤差の二乗は正確に足し合わされる。表現形式を初めて使うときにヘッダ費用が発生するなら、全体の誤差予算をどう配分すればよいか。帯状に分割したファイル形式を対象に検算用の解法を示す。

## Lean 証明と検証範囲

[定理3.5](MCCTheory/Circuit/Dual.lean) では、同じ中心集合と二つの最小値を示す証拠が、どの体でも使える。命題4.1では、[最適性の証明](MCCTheory/Tree/DPCorrect.lean)で仮定する仕様を満たす[局所表を構成した](MCCTheory/Tree/DPOffers.lean)。定理7.1では、[ライブラリと各タスクの導出](MCCTheory/Grammar/Joint.lean)が共同最適値を達成することを証明した。

[第8節の確率評価](MCCTheory/Evidence/Policy.lean)は、接頭語自由な符号を固定して Lean で証明した。各方策について、観測値は $[0,1]$ に入り、互いに独立で同じ平均をもつと仮定する。木の具体的な符号化、別途行う有限検算、記録済み命令列の再解析は Lean の検査対象外である。

Lean 4.37.1 と mathlib の版は `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` で固定している。リポジトリのルートで次を実行する。

~~~sh
lake build
lake env lean checks/Verify.lean
~~~

`make lean` でも同じ検証を実行できる。[検査ファイル](checks/Verify.lean) は各宣言の型と、推移的に依存するすべての公理を表示する。

## 検算と再現手順

| コマンド | 内容 |
| --- | --- |
| `make check` | Python 3.10 以上の標準ライブラリで有限例を検算する。アサーションは有効にしておく。 |
| `make audit` | `make check` に加えて、C++17 でビット配線を全列挙する。 |
| `make paper` | TeX Live の `pdflatex` で主論文を組版する。 |
| `make verify` | `make lean`、`make audit`、`make paper` を実行する。 |
| `make figures` | Matplotlib でグラフを再生成する。 |
| `make supplements` | 技術補遺2本を再組版する。 |

次の検算は個別にも実行できる。

~~~sh
python3 -B treelab/test_tree.py
python3 -B circuitlab/audit_tree.py --check
python3 -B reuselab/replay.py
python3 -B reuselab/support.py
python3 -B reuselab/sweep.py
python3 -B reuselab/check_lemmas.py
~~~

- [treelab](treelab/README.md) は木で表せる行列を認識し、動的計画法で最適化した回路を生成・実行する。5,658件の最適値を全探索と比較した。
- [circuitlab](circuitlab/README.md) は2元体上で、辺が5本以下の互いに同型でない根付き木37種類をすべて調べる。一般回路を緩和した条件で独立に列挙した結果は、827個のパレート点すべてで木上の構成と一致した。
- [reuselab](reuselab/README.md) は15行列で記録済みの候補を再解析する。トークン上限1から46まですべての結果を保存した。上限17は結果を見てから選んだ。必要な命令名の集合を使う動的計画法は実装済みで、一般の文法を扱うアルゴリズムは理論上の結果である。

## 適用範囲と限界

実数上で目標と出力がともに二値行列なら、係数不一致数の合計は二乗フロベニウス誤差に等しい。出力に任意の実数を許す場合に同じ最適性が成り立たないことを反例で示した。

ゲート数、中間値の格納枠、保存バイト数、命令トークン数、実行時間はそれぞれ異なる費用を測る。再解析では記録済みの候補を使い、実行時間は測定していない。第8節は独立同分布のタスクを仮定する。記録済みの15行列だけから未知の入力での改善は結論できない。

第10節では、三角行列の rigidity、部分木の充填と被覆、固定命令列のトークン節約、対の被覆、影響伝播の閾値に関する先行研究と比較した。外部査読と新規性の最終判定はまだ済んでいない。
