import Gerschgorin.Proof

namespace Gerschgorin

/-- 二阶矩阵只需检查两个圆盘，各自的半径就是另一个元素的模。 -/
theorem two_by_two (A : Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ}
    (hz : Module.End.HasEigenvalue A.toLin' z) :
    ‖z - A 0 0‖ ≤ ‖A 0 1‖ ∨ ‖z - A 1 1‖ ≤ ‖A 1 0‖ := by
  obtain ⟨i, hi⟩ := (mem_region_iff A z).mp (eigenvalue_mem_region hz)
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have cases2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases cases2 i with rfl | rfl
  · left
    simpa only [radius, h0, Finset.sum_singleton] using hi
  · right
    simpa only [radius, h1, Finset.sum_singleton] using hi

end Gerschgorin
