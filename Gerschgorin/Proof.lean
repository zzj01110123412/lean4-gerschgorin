import Gerschgorin.Defs

namespace Gerschgorin

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℂ} {z : ℂ} {v : n → ℂ}

/-- 若第 i 个分量的模最大且非零，则特征值落在第 i 个行圆盘内。 -/
theorem mem_disc_of_max (hv : A.mulVec v = z • v) (i : n)
    (hi : v i ≠ 0) (hmax : ∀ j, ‖v j‖ ≤ ‖v i‖) : z ∈ disc A i := by
  -- 取特征方程的第 i 行，再把对角项移到左边。
  have hrow : ∑ j, A i j * v j = z * v i := congrFun hv i
  have hoff : (z - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [sub_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i), hrow]
  -- 两边同乘正数 ‖v i‖，然后用三角不等式逐项估计。
  change ‖z - A i i‖ ≤ radius A i
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hi)
  rw [← norm_mul, hoff, radius, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)

/-- Gerschgorin 圆盘定理。复方阵的每一个特征值都属于行圆盘的并集。 -/
theorem eigenvalue_mem_region (hz : Module.End.HasEigenvalue A.toLin' z) :
    z ∈ region A := by
  obtain ⟨v, he, hv⟩ := hz.exists_hasEigenvector
  -- 非零特征向量保证存在非零分量，也排除了空指标集。
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨k, Finset.mem_univ k⟩
  have hmax : ∀ j, ‖v j‖ ≤ ‖v i‖ := fun j => hm j (Finset.mem_univ j)
  have hi : v i ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hk).trans_le (hmax k))
  exact Set.mem_iUnion.mpr ⟨i, mem_disc_of_max (Module.End.mem_eigenspace_iff.mp he) i hi hmax⟩

end Gerschgorin
