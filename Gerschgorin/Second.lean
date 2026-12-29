import Gerschgorin.Counting

noncomputable section
open Polynomial Matrix Set
open scoped Classical
namespace Gerschgorin
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- 由指标集 s 选中的圆盘的并集。 -/
def cluster (A : Matrix n n ℂ) (s : Finset n) : Set ℂ :=
  ⋃ i : ↥s, disc A i.val

lemma inside {A : Matrix n n ℂ} {s : Finset n} {i : n} (hi : i ∈ s) :
    disc A i ⊆ cluster A s :=
  Set.subset_iUnion (fun j : ↥s => disc A j.val) ⟨i, hi⟩

lemma compact_cluster (A : Matrix n n ℂ) (s : Finset n) :
    IsCompact (cluster A s) := by
  apply isCompact_iUnion
  intro i
  have he : disc A i.val = Metric.closedBall (A i.val i.val) (radius A i.val) := by
    ext z
    exact mem_closedBall_iff_norm.symm
  rw [he]
  exact isCompact_closedBall _ _

/-- 只缩放非对角元。 -/
def deform (A : Matrix n n ℂ) (t : unitInterval) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = j then A i j else (t.val : ℂ) * A i j

omit [Fintype n] in
lemma continuous_deform (A : Matrix n n ℂ) : Continuous (deform A) := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · simp [deform, h, continuous_const]
  · simp only [deform, of_apply, if_neg h]
    exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const

lemma shrink (A : Matrix n n ℂ) (t : unitInterval) (i : n) :
    disc (deform A t) i ⊆ disc A i := by
  have hr : radius (deform A t) i ≤ radius A i := by
    apply Finset.sum_le_sum
    intro j hj
    have h := (Finset.mem_erase.mp hj).1.symm
    rw [deform, of_apply, if_neg h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  intro z hz
  change ‖z - deform A t i i‖ ≤ radius (deform A t) i at hz
  have he : deform A t i i = A i i := if_pos rfl
  rw [he] at hz
  exact hz.trans hr

lemma start_roots (A : Matrix n n ℂ) :
    (deform A 0).charpoly.roots = Finset.univ.val.map (fun i => A i i) := by
  apply (roots_iff_eval _ _).mpr
  intro z
  rw [eval_char]
  have he : z • (1 : Matrix n n ℂ) - deform A 0 =
      Matrix.diagonal (fun i => z - A i i) := by
    ext i j
    by_cases h : i = j <;> simp [deform, h, Matrix.one_apply, Matrix.diagonal_apply]
  rw [he, Matrix.det_diagonal]

/-- Gerschgorin 第二定理。两组闭圆盘的并集不相交时，选中组含有
恰好 s.card 个特征值，按代数重数计。组内圆盘可以重叠。 -/
theorem second (A : Matrix n n ℂ) (s : Finset n)
    (hd : Disjoint (cluster A s) (cluster A sᶜ)) :
    eigenCount A (cluster A s) = s.card := by
  -- 第一圆盘定理保证沿途所有根都留在两个固定区域中。
  have hall : ∀ t, ∀ z ∈ (deform A t).charpoly.roots, z ∈ cluster A s ∪ cluster A sᶜ := by
    intro t z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (eigenvalue_mem_region (root_eigen hz))
    by_cases h : i ∈ s
    · exact Or.inl (inside h (shrink A t i hi))
    · exact Or.inr (inside (Finset.mem_compl.mpr h) (shrink A t i hi))
  have hc := count_constant (continuous_deform A) (compact_cluster A s)
    (compact_cluster A sᶜ) hd hall
  have hend : deform A 1 = A := by
    ext i j
    simp [deform]
  rw [hend, count_list (start_roots A)] at hc
  -- 起点为对角矩阵，每个指标贡献一个根，即使多个对角元相同。
  have hs : (Finset.univ.filter fun i => A i i ∈ cluster A s) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi : A i i ∈ disc A i := by
      change ‖A i i - A i i‖ ≤ radius A i
      simpa using radius_nonneg A i
    constructor
    · intro hu
      by_contra hn
      exact Set.disjoint_left.mp hd hu (inside (Finset.mem_compl.mpr hn) hi)
    · exact fun h => inside h hi
  rw [hs] at hc
  exact hc

/-- 显式给出 k 和每对跨组圆盘的分离条件的版本。 -/
theorem second_of_pairwise (A : Matrix n n ℂ) (s : Finset n) {k : ℕ}
    (hk : s.card = k)
    (h : ∀ i ∈ s, ∀ j ∉ s, Disjoint (disc A i) (disc A j)) :
    eigenCount A (cluster A s) = k := by
  rw [← hk]
  apply second
  apply Set.disjoint_left.mpr
  intro z hu hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  exact Set.disjoint_left.mp (h i.val i.property j.val (Finset.mem_compl.mp j.property)) hi hj

end Gerschgorin
