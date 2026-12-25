# Proof Outline: `cubicCanonicalYangPairBound` (PC-000476)

Every step below is completely formalized in [`submission/Solution.lean`](submission/Solution.lean) (Lean `v4.35.0`, namespace `PC476Proof`), with zero `sorry` and zero custom axioms.

## 1. Elementary $\ell^2$ Operator Norm (`section OpNorm`)

We define `OpNormLe A c` as $c \ge 0$ and $\sum_i \|(Av)_i\|^2 \le c^2 \sum_i \|v_i\|^2$ for all $v : \iota \to \mathbb{C}$, establishing closure under addition, real/complex scaling, multiplication, adjoints, finite sums, principal submatrices (`OpNormLe.of_submatrix`), unitary invariance (`OpNormLe.of_unitary`), and the entry bound $\|A_{ij}\| \le c$ (`OpNormLe.entry_norm_le`).

## 2. Spectral Calculus, Peierls–Bogoliubov, and Schatten–Hölder (`section Spectral`)

Using `Matrix.IsHermitian.spectral_theorem`, we prove `exp_smul_hermitian`, `exp_add_smul_hermitian`, and `trace_exp_neg_pos`. From two applications of Jensen's inequality for $\exp$ on the eigenbases of $A$ and $A + B$, we obtain the **Peierls–Bogoliubov inequality** (`peierls_bogoliubov`):
$$\operatorname{Re}\operatorname{Tr}(e^A)\,\exp\!\left(\frac{\operatorname{Re}\operatorname{Tr}(B e^A)}{\operatorname{Re}\operatorname{Tr}(e^A)}\right) \le \operatorname{Re}\operatorname{Tr}(e^{A+B}).$$
From `Complex.norm_le_of_forall_mem_frontier_norm_le` applied to $g(w)e^{\varepsilon(w^2 - 1)}$, we prove Hadamard's three-lines lemma (`hadamard_three_lines`), and by induction on chain length obtain the **generalized Schatten–Hölder bound** (`norm_trace_expChain_le`): for Hermitian $H$, operators $B_k$ with `OpNormLe B_k c_k`, and $\Delta_k \ge 0$ with $\sum_k \Delta_k = 1$,
$$\left\|\operatorname{Tr}\!\left(\prod_{k} B_k e^{-\Delta_k H}\right)\right\| \le \left(\prod_k c_k\right) \operatorname{Tr}(e^{-H}).$$

## 3. Duhamel Formula and Iterated Integrals (`section Duhamel`)

Inside `PC476Proof`, we open `Matrix.Norms.Operator` and align `TopologicalSpace`, `AddCommGroup`, and `Module ℝ` on `Matrix m n ℂ` with `Matrix.linftyOpNormedAddCommGroup` / `Matrix.linftyOpNormedSpace` so `HasDerivAt`, `Continuous`, `ENormedAddMonoid`, and `intervalIntegral` share one consistent instance hierarchy. We prove:
- `hasDerivAt_exp_line` and `hasDerivAt_toAux` for sorted time-ordered products `toAux`,
- `toAux_ftc`: $T(H + D) - T(H) = -\beta \int_0^1 \mathcal{D}(H + sD; D)\,ds$,
- `iterInt` over $[0,1]^k$ with `iterInt_swap` (via `MeasureTheory.integral_integral_swap`), `iterInt_pow_prod`, and `iterInt_duhamel_pre_le`,
- `trace_eq_zero_of_charge_shift`: if $QA - AQ = qA$ ($q \ne 0$) and $[Q, X] = 0$, then $\operatorname{Tr}(AX) = 0$.

## 4. Fermionic Bond Algebra and the $c = 3$ Partition Bound (`section Fermions`)

From the definition of `annihilate`, we prove the CAR identities (`hopTerm_sq`), yielding `OpNormLe (bondOp t b) (2 * |t|)` and `OpNormLe (pairOp p q) 1`. We define `subsetCharge X` and `subsetParity X` and prove:
- `bondOp_commute_subsetCharge_of_not_crosses`,
- `bondOp_anticomm_subsetParity_of_crosses`,
- `pairOp_charge_shift`.

For `partition_bound`, given disjoint $X, Y \subset \Lambda$ and weights $w_b \in [0, 1]$ with $w_b = 0$ on $E_{\mathrm{bnd}} = \partial X \cup \partial Y$ and $w_b = 1$ on $E_{\mathrm{out}}$ (bonds disjoint from $X \cup Y$), let $E_{\mathrm{int}}$ be the remaining internal bonds ($|E_{\mathrm{int}}| \le 3(|X| + |Y|)$).
- Setting $w_0 = \mathbf{1}_{E_{\mathrm{out}}}$: every bond outside $E_{\mathrm{out}}$ crosses $\{x\}$ for some $x \in X \cup Y$, and $H(w_0)$ commutes with `subsetParity {x}`, so the linear term vanishes and Peierls–Bogoliubov gives $\operatorname{Tr}(e^{-\beta H(w_0)}) \le Z$. Weyl's inequality (`trace_exp_neg_le_of_opNormLe`) gives
  $$Z(H(w)) \le \exp\!\Bigl(2\beta|t| \sum_{b \in E_{\mathrm{int}}} w_b\Bigr)\, Z.$$
- Setting $w_1 = \mathbf{1}_{E_{\mathrm{out}} \cup E_{\mathrm{int}}}$: every bond in $E_{\mathrm{bnd}}$ crosses $X$ or $Y$, and $H(w_1)$ commutes with both `subsetParity X` and `subsetParity Y`, so again Peierls–Bogoliubov gives $\operatorname{Tr}(e^{-\beta H(w_1)}) \le Z$, and Weyl gives
  $$Z(H(w)) \le \exp\!\Bigl(2\beta|t| \sum_{b \in E_{\mathrm{int}}} (1 - w_b)\Bigr)\, Z.$$
- Taking the minimum of the two sums yields $\le |E_{\mathrm{int}}|/2 \le \frac{3}{2}(|X| + |Y|)$, giving
  $$Z(H(w)) \le \exp\bigl(3\beta|t|(|X| + |Y|)\bigr)\, Z.$$

## 5. Stopping-Tree Expansion (`section StoppingTree`)

We define valid cluster-growth sequences `IsValidOrder R T seq`, `IsTreeExt R T`, and exact Brydges–Kennedy stopping weights `seqWeight R seq`, proving `sum_seqWeight_eq_one` by induction via `crosses_front_isValidOrder` (moving any frontier edge of $T$ to the front). Using interpolation weights `activeW`/`stoppedW` and monomials `seqMono` (`iterInt_seqMono`), `expand_cluster` applies FTC at each step, kills unstopped terms by `trace_eq_zero_of_charge_shift`, expands Duhamel derivatives on frontier bonds disjoint from `base`, and bounds the result by `stopSum` and hence by a sum over `IsTreeExt {root} T` (`stopSum_nil_le_treeSum`).

## 6. Elementary Tree Counting and Critical Margin (`section TreeCount`)

We define recursive finite trees `BTree : ℕ → Type` (`BTree 0 = Unit`, `BTree (n+1) = Fin 5 → Option (BTree n)`) and `RTree n = Fin 6 → Option (BTree n)`.
- `sum_BTree_edges_succ` gives $r_{n+1} = (1 + x r_n)^5$; for $0 \le x \le 256/3125$, induction gives $r_n \le 3125/1024$ (`sum_BTree_edges_le`) and hence $\sum_{t \in \mathrm{RTree}\,n} x^{e(t)} \le (5/4)^6 = 15625/4096$ (`sum_RTree_edges_le`).
- Using cut colorings (`exists_cut_coloring`) and path avoidance (`reach_avoid_parent_edge`, `reach_step_first`), `encodeR` maps every `IsTreeExt {x₀} T` injectively into `RTree |Λ|` preserving edge count (`encodeR_spec`).
- Using `Real.exp_bound (n := 5)`, `exp_three_div_28_le` proves $e^{3/28} \le 1114/1000$, and `critical_margin_le` proves $\frac{51}{50}\cdot\frac{1}{14} e^{3/28} \le \frac{256}{3125}$.
- Using `one_add_quad_le_pow` and `sq_succ_le_pow`, $(k + 1)^2 \le 10^5 (51/50)^k$, giving `sum_treeExt_sq_le` and `sum_treeExt_lin_le` both $\le 4 \times 10^5$.

## 7. Schur Row-Sum Bound and Main Theorem (`section MainProof`)

For fixed $p = (x_0, \sigma_0; x_1, \sigma_1)$, we partition $q = (y_0, \tau_0; y_1, \tau_1)$ into four exhaustive sets:
- $c_D$: both sites in $\{x_0, x_1\}$ ($\le 16$ pairs, each $|\Gamma_{pq}| \le 1$),
- $c_A$: not in $c_D$, $x_1 \in \{y_0, y_1\}$ (single cluster from $x_0$ reaching the other site of $q$; sum $\le 8 e^{3\beta|t|} \cdot 4\times 10^5$),
- $c_B$: not in $c_D$, $x_0 \in \{y_0, y_1\}$, $x_1 \notin \{y_0, y_1\}$ (single cluster from $x_1$; sum $\le 8 e^{3\beta|t|} \cdot 4\times 10^5$),
- $c_C$: $\{x_0, x_1\} \cap \{y_0, y_1\} = \emptyset$ (cluster $X$ from $x_0$ stopping when $q(X) = 0$; either both sites of $q$ lie in $X$, or a second disjoint cluster $Y$ grows from $x_1$ to hit the remaining site of $q$; sum $\le 4 e^{3\beta|t|}\cdot 4\times 10^5 + 8 e^{6\beta|t|}\cdot (4\times 10^5)^2$).

Since $e^{3\beta|t|} \le e^{3/28} \le 2$, the total row sum is at most
$$16 + 20 \cdot 2 \cdot 4 \times 10^5 + 8 \cdot 4 \cdot 16 \times 10^{10} < 10^{13}.$$
Finally, `cubicCanonicalYangPairBound` expands $\operatorname{Tr}(B_u^\dagger B_u W)/Z = \sum_{p,q} u_p^* u_q \Gamma_{pq}$, uses Hermiticity $|\Gamma_{qp}| = |\Gamma_{pq}|$ and AM-GM $|u_p||u_q| \le (|u_p|^2 + |u_q|^2)/2$, and applies `row_sum_pair_bound` to conclude.
