/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSpeed

/-! # The electric work bound closes the velocity hypothesis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


def radius (v : ℝ≥0) (D : Flight.Field) (q : Fin 6 → ℝ) (P t : ℝ) (x : Space) :=
  P + ‖q‖ * work v D t x

theorem Budget.radius_range (a : Budget v D T W) (h : t ∈ Icc 0 T) (x : Space) :
    radius v D q P t x ∈ Icc P (P+‖q‖*W) :=
  ⟨le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (a.controls h x).1),
    add_le_add_right (mul_le_mul_of_nonneg_left (a.controls h x).2 (norm_nonneg _)) _⟩

theorem Budget.leg (u : Budget v D T W)
    (pm : ∀ i, 0 < m i) (z : Phase) (H : Flight.Field)
    (ps : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (start : ‖z.2.2‖ ≤ radius v D q P s z.1)
    (motion : LipschitzOnWith v (fun r => (run m q pm D H s r z).1) (Icc s t)) :
    ‖(run m q pm D H s t z).2.2‖ ≤ radius v D q P t (run m q pm D H s t z).1 := by
  let γ := fun r => (run m q pm D H s r z).1
  have c : Continuous γ := (Species.joint m q pm D H).fst.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have g : Continuous (fun r => ‖q‖ * ‖D.val r (γ r)‖) :=
    continuous_const.mul ((D.cont.comp (continuous_id.prodMk c)).norm)
  have k := path_work (q:=q z.2.1) D H (pm z.2.1) g (z.1,z.2.2)
    (fun r _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm q z.2.1) (norm_nonneg _)) st
  rw [intervalIntegral.integral_const_mul] at k
  have w := u.advance motion ps st ht
  rw [show (run m q pm D H s s z).1 = z.1 by simp [run]] at w
  unfold radius at *
  change ‖(run m q pm D H s t z).2.2‖ - ‖z.2.2‖ ≤ _ at k
  unfold γ at k
  linarith only [start,k,mul_le_mul_of_nonneg_left w (norm_nonneg q)]

private theorem momentum_cont (s : ℝ) (z : Phase) :
    Continuous (fun r => ‖(run m q pm D H s r z).2.2‖) :=
  continuous_iff_continuousAt.mpr fun r =>
    ((lorentz (q z.2.1) D H (pm z.2.1)).ode s r (z.1,z.2.2)).continuousAt.snd.norm

set_option maxHeartbeats 450000 in
/-- A compact speed bound is only needed for momenta one unit above
the desired radius. If a flight first reached this larger value it
would have been within the work estimate up to that moment. -/
theorem Budget.carry (u : Budget v D T W) (pm : ∀ i, 0 < m i)
    (c : Slow m (P+‖q‖*W+1) v) (H : Flight.Field) (z : Phase)
    (ps : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (start : ‖z.2.2‖ ≤ radius v D q P s z.1) :
    ‖(run m q pm D H s t z).2.2‖ ≤ radius v D q P t (run m q pm D H s t z).1 := by
  refine u.leg pm z H ps st ht start (slow_leg c pm q D H z ?_)
  intro b hb
  by_contra! high
  have x : Continuous (fun r => ‖(run m q pm D H s r z).2.2‖) :=
    momentum_cont s z
  have y := (start.trans (u.radius_range ⟨ps,st.trans ht⟩ z.1).2).trans_lt (lt_add_one _)
  obtain ⟨r,hr,e,k⟩ := crossing x hb.1 (by simpa [run] using y) high.le
  have f := u.leg pm z H ps hr.1 (hr.2.trans (hb.2.trans ht)) start (slow_leg c pm q D H z k)
  have d := f.trans (u.radius_range ⟨ps.trans hr.1,hr.2.trans (hb.2.trans ht)⟩ _).2
  exact (lt_add_one _).not_ge (e.symm.le.trans d)

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
