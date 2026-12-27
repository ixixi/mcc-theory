# Optimal Two-Stage Linear Circuits on Trees and Reusable Instruction Libraries

**English** · [日本語](#木上の二段線形回路と再利用命令の共同最適化)

[Preprint v3.3 (PDF, 17 pages)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](FORMALIZATION.md) · [Proof audit](PROOF_AUDIT.md) · [Trace analysis](reuselab/README.md)

Which intermediate values should a circuit save? Which instructions can a program reuse on a different input? This repository contains the preprint, Lean 4 proofs, and reproducible checks for a model that optimizes both decisions together.

**One more gate cuts the total cost from 28 to 23.** In Section 1, two tasks compute prefix sums on separate inputs. Choosing the fewest gates for each task costs 28 units once we include the instructions. With one extra gate, both tasks can save the sum of the first four terms on their respective inputs and share a single nine-instruction definition. Section 7 shows how to count the call just once even when it spans a grammar boundary. [Check the example in Lean](MCCTheory/Reuse/Intro.lean).

Two optional supplements cover [bit routing](routing/main.pdf) and [error budgets and file costs](bridge/allocation.pdf). The main paper is self-contained.

## Main results

1. **Sharing values within a circuit.** Consider a binary matrix with an all-ones column. Assume that any two column supports are nested or disjoint. Its rows can be represented by path sums on a rooted tree. Over any field, a two-stage circuit with arbitrary two-input linear gates can be replaced by path sums and signed corrections. This preserves all bounds on shared values, shared gates, private gates per row, and coefficient mismatches per row, even when the original circuit uses cancellation. With the row budgets fixed, one circuit attains both shared minima. In Figure 1, three rows certify the minimum of three shared values, and two of those rows certify the minimum of six shared gates.
2. **Reusing instructions across inputs.** For fixed instruction streams, count the gaps between consecutive instructions that at least one available macro spans. Count each gap once. The best parse saves between half that count and the full count in tokens. Allowing a choice of plans changes the problem. With a finite menu and adjustable plan costs, the gain can be any monotone integer-valued function of the library that is zero on the empty set. This is a worst-case result for that model.
3. **Selecting a library in batches.** Each independently callable name takes one slot. For each task and gain threshold, consider the inclusion-minimal sets of names that reach it within budget. Theorem 6.1 gives a guarantee when the greedy batch size is at least the size of the largest such set. With unfavorable tie-breaking, finite examples attain the bounds both when leftover slots may go unused and when a final smaller batch is chosen optimally.
4. **Choosing storage, computation, and the library together.** The parser keeps track of partially matched calls while a grammar generates candidate plans. For a fixed task order, the algorithm tracks each name from its first eligible task to its last. The maximum number of simultaneously active names controls the exponential factor. Section 7 gives an exact optimum over the grammar's candidates. Converting an arbitrary circuit to tree form can change its shortest description.

## Lean proofs and verification

The [proof map](FORMALIZATION.md) covers all 10 numbered results. The audit checks **174 public theorems and lemmas in 46 modules**. In [Theorem 3.5](MCCTheory/Circuit/Dual.lean), the same centers and witnesses for both minima work over every field. Lean also verifies the [probability bound in Section 8](MCCTheory/Evidence/Policy.lean).

For Proposition 4.1 and Theorem 7.1, Lean proves optimality and bounds the numbers of states and candidates. The paper gives the running-time arguments, reconstruction procedures, and the specific encoding of the tree.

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

[Preprint v3.3（英語PDF・17ページ）](paper/main.pdf) · [LaTeX ソース](paper/main.tex) · [Lean 証明の対応表](FORMALIZATION.md) · [証明監査表](PROOF_AUDIT.md) · [命令列の再解析](reuselab/README.md)

回路の計算途中でどの値を保存するか。別の入力でもどの命令を再利用できるか。この二つを同時に最適化するモデルについて、プレプリント、Lean 4 による証明、検算用のコードを収録した。

**ゲートを一つ増やすと、合計費用が28から23に下がる。** 第1節では、二つのタスクが別々の入力で接頭和を計算する。それぞれゲート数が最小の計画を選ぶと、命令の記述を含めた費用は28になる。ゲートを一つ増やすと、各タスクが自分の入力で先頭4項の和を保存でき、9命令からなる一つの定義を共有できる。第7節では、呼出しが文法上の境界をまたいでも1回分だけ課金する方法を示す。[導入例の Lean 証明](MCCTheory/Reuse/Intro.lean) も参照できる。

技術補遺は [ビット配線](routing/main.pdf) と [誤差配分とファイルの費用計算](bridge/allocation.pdf) の2本。主論文は単独で読める。

## 中心となる主張

1. **回路内で計算結果を共有する。** 全行で1となる列があり、任意の2列で1の位置集合が互いに素か包含関係にある二値行列を考える。各行は根付き木の経路和で表せる。任意の体上で、任意の二入力線形ゲートを使う二段回路を、木の経路和と符号付き補正で置き換えられる。元の回路が相殺を利用していても、共有値数、共有ゲート数、各行の専用ゲート数と係数不一致数の上限をすべて守れる。行ごとの上限を固定すると、一つの回路が共有値数と共有ゲート数の最小値を同時に達成する。図1では、3行で共有値数の最小値が3、そのうち2行で共有ゲート数の最小値が6と証明できる。
2. **別の入力で命令を再利用する。** 命令列を固定し、利用可能なマクロがまたぐ隣接命令間の境界を重複なく数える。最適な分割で節約できるトークン数は、境界数の半分以上、境界数以下になる。複数の計画から選べる場合は事情が変わる。有限個の候補とその費用を指定できるモデルでは、空集合で0となる任意の単調な整数値関数を、ライブラリの選択による利得として実現できる。この結果はモデル上の最悪例に関するものだ。
3. **ライブラリに加える命令をまとめて選ぶ。** 独立に呼び出せる命令名一つにつき1枠を使う。タスクと目標利得ごとに、予算内で目標を達成する命令名の包含極小集合を考える。貪欲法のバッチサイズがこれらの集合の最大サイズ以上なら、定理6.1の保証が成り立つ。同点時に不利な選択を許すと、余りの枠を使わない場合にも、最後に残った枠で最良の組を選ぶ場合にも、保証に等号が成立する有限例がある。
4. **格納方法、計算手順、ライブラリを同時に選ぶ。** 文法で計画の候補を生成しながら、パーサが照合途中の呼出しを追跡する。タスクの順序を固定し、各命令名を最初に利用できるタスクから最後に利用できるタスクまで追跡する。同時に追跡する命令名の最大数が計算量の指数部分を決める。第7節はその文法が生成する候補全体での厳密解を与える。任意の回路を木の形に変換すると、最短の記述長は変わり得る。

## Lean 証明と検証範囲

[証明の対応表](FORMALIZATION.md) は本文の番号付き10命題すべてを扱う。検査対象は **46モジュールの公開定理・補題174件**。[定理3.5](MCCTheory/Circuit/Dual.lean) では、同じ中心集合と二つの最小値を示す証拠が、どの体でも使える。[第8節の確率評価](MCCTheory/Evidence/Policy.lean) も Lean で証明した。

命題4.1と定理7.1では、最適値の達成と状態数・候補数の上界を Lean で証明した。実行時間の解析、解の復元手順、木の具体的な符号化は論文で説明している。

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
