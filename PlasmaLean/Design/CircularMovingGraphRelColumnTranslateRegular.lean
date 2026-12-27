/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateJump

/-! # The locally Lipschitz force increment after removing the transported steps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {K : Set (ℝ × Y)} {F : ℝ × Y → ℝ}

theorem speed_increment (k : IsCompact K) (i : Fin 6) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K, ∀ u : Y, ‖u‖ ≤ 1 →
      ‖Average.V (masses i) z.2.2 - Average.V (masses i) (z.2.2-u.2)‖ ≤ A*‖u‖ := by
  obtain ⟨R,r⟩ := k.exists_bound_of_continuousOn
    ((continuous_snd.comp continuous_snd).continuousOn)
  have h := Average.V_smooth (masses_pos i)
  let S := closedBall (0:Space) (R+1)
  obtain ⟨A,l⟩ := (isCompact_closedBall (0:Space) (R+1)).exists_bound_of_continuousOn
    (h.continuous_fderiv (by simp)).continuousOn
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro z a u hu
  have s : ‖z.2.2‖ ≤ R := r z a
  have b : z.2.2 ∈ S := mem_closedBall_zero_iff.mpr (by linarith)
  have c : z.2.2-u.2 ∈ S := mem_closedBall_zero_iff.mpr
    ((norm_sub_le _ _).trans (add_le_add s ((norm_snd_le u).trans hu)))
  have d := (convex_closedBall (0:Space) (R+1)).norm_image_sub_le_of_norm_fderiv_le
    (C:=max A 0) (f:=Average.V (masses i)) (fun x _ => h.differentiable (by simp) x)
    (fun x hx => le_max_of_le_left (l x hx)) c b
  rw [sub_sub_cancel] at d
  exact d.trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (le_max_right _ _))

private theorem cross_add (v B C : Space) : cross v (B+C) = cross v B + cross v C :=
  (crossBilinear v).map_add _ _

theorem force_split (e : ℝ) (i : Fin 6) (E B E' B' G C G' C' p q : Space) :
    Change.force e (E+G) (B+C) i p - Change.force e (E'+G') (B'+C') i q -
      (Change.force e E B i q - Change.force e E' B' i q) =
    charges e i • (G-G' + cross (Average.V (masses i) p - Average.V (masses i) q) (B+C)
      + cross (Average.V (masses i) q) (C-C')) := by
  simp only [Change.force,← smul_sub,cross_sub_left,cross_sub_right,cross_add]
  congr 1
  abel

variable (r : Realization T e M P D Z L d par angle H l r₀)

def along (i : Fin 6) (z : ℝ × Y) :=
  lineField e (signalE r) (signalB r) i z.1 z.2

def remainder (i : Fin 6) (z : ℝ × Y) (u : Y) : Y :=
  along r i z - along r i (shift z u) - (0,jump e H i z u)

theorem remainder_snd (i : Fin 6) (z : ℝ × Y) (u : Y) :
    (remainder r i z u).2 =
      let v := Average.V (masses i) z.2.2
      let v' := Average.V (masses i) (z.2.2-u.2)
      let x := (z.1,z.2.1)
      let y := (z.1,z.2.1-u.1)
      charges e i • ((r.Y x).1 - (r.Y y).1 + cross (v-v') (signalB r x)
        + cross v' ((r.Y x).2 - (r.Y y).2)) := by
  exact force_split e i _ _ _ _ _ _ _ _ _ _

theorem line_meas (e : ℝ) (i : Fin 6) {E B : ℝ × ℝ → Space} (m : Measurable E)
    (n : Measurable B) : Measurable (fun z : ℝ × Y => lineField e E B i z.1 z.2) := by
  have s := (PiLp.continuous_apply 2 _ 2).comp (Average.V_smooth (masses_pos i)).continuous
  have f := force_meas e i m n
  have x : Measurable (fun z : ℝ × Y => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have p : Measurable (fun z : ℝ × Y => z.2.2) := measurable_snd.snd
  exact (s.measurable.comp p).prodMk (f.comp (x.prodMk p))

theorem along_meas (i : Fin 6) : Measurable (along r i) :=
  line_meas e i (signal_meas r).1 (signal_meas r).2

theorem remainder_meas (i : Fin 6) :
    Measurable (Function.uncurry (remainder r i)) := by
  have m := along_meas r i
  exact ((m.comp measurable_fst).sub (m.comp shift_cont.measurable)).sub
    (measurable_const.prodMk (physical_jump_meas r i))

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
