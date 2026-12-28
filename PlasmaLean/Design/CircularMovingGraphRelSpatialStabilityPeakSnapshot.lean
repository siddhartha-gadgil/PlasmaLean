/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakIntegrated

/-! # Local reference profiles for a translated sensor comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

abbrev Frame := Space × Space × Cell
abbrev Atlas := ℝ × Space → Frame

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}

/-- The frame stores the actual compared electric and magnetic fields and
the six momentum densities. No moment of order one or higher is required. -/
structure Snapshot (D H : Flight.Field) (s : ℝ) (g : Total) (x : Space)
    (A β : ℝ) (u : Frame) (Z : ℝ) : Prop where
  electric : ‖u.1‖ ≤ β
  support : ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall 0 A → u.2.2 p = 0
  front : ‖D.val s x - u.1‖ ≤ Z
  rear : ‖H.val s x - u.2.1‖ ≤ Z
  phase : (∫ p, |g (x,p) - u.2.2 p| ∂Species.μ) ≤ Z

structure Fits (D H : Flight.Field) (f : ℝ → Total) (x : Space) (A β τ : ℝ)
    (V : Atlas) (Z : ℝ × Space → ℝ) : Prop where
  reference : Integrable V
  measurable : StronglyMeasurable V
  error : Integrable Z
  meas : Measurable Z
  pos : ∀ z, 0 ≤ Z z
  approx : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ∀ᵐ y : Space, y ∈ ball (0:Space) (2*τ+5) →
    Snapshot D H s (f s) (y+x) A β (V (s,y)) (Z (s,y))

private theorem proj_snd {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E × F) : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _

private theorem proj_fst {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E × F) : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _

variable {w w' : Frame} {l l' : ℝ}

theorem Snapshot.tail (a : Snapshot D H s g x A β w l)
    (i : Integrable (fun p => g (x,p)) Species.μ) :
    mass A g x ≤ l := by
  have m := (i.sub (L1.integrable_coeFn w.2.2)).abs
  refine le_trans ?_ ((setIntegral_le_integral (s:=(allSlots A)ᶜ) m
    (ae_of_all _ fun _ => abs_nonneg _)).trans a.phase)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a.support,ae_restrict_mem (slots_meas A).compl] with p j k
  simp only [Pi.sub_apply,j (fun h => k ⟨mem_univ _,h⟩),sub_zero]

theorem Snapshot.phase_shift (a : Snapshot D H s g x A β w l)
    (b : Snapshot D H s g (x+y) A β w' l')
    (i : Integrable (fun p => g (x,p)) Species.μ)
    (j : Integrable (fun p => g (x+y,p)) Species.μ) :
    phaseShift g y x ≤ l + l' + ‖w' - w‖ := by
  have o := (i.sub (L1.integrable_coeFn w.2.2)).abs
  have p := (j.sub (L1.integrable_coeFn w'.2.2)).abs
  have h := (L1.integrable_coeFn (w'.2.2 - w.2.2 : Cell)).norm
  have c : ‖w'.2.2-w.2.2‖ ≤ ‖w'-w‖ :=
    (proj_snd (w'.2-w.2)).trans (proj_snd (w'-w))
  rw [L1.norm_eq_integral_norm] at c
  refine le_trans ?_ (add_le_add (add_le_add a.phase b.phase) c)
  simp only [Pi.sub_apply] at o p
  rw [← integral_add' o p,← integral_add' (o.add p) h]
  apply integral_mono_ae (j.sub i).abs ((o.add p).add h)
  filter_upwards [Lp.coeFn_sub w'.2.2 w.2.2] with u hu
  simp only [hu,Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs]
  rw [show g (x+y,u) - g (x,u) = -(g (x,u)-w.2.2 u) + (g (x+y,u)-w'.2.2 u) +
      (w'.2.2 u-w.2.2 u) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg])

theorem Snapshot.field_shift (a : Snapshot D H s g x A β w l)
    (b : Snapshot D H s g (x+y) A β w' l') :
    fieldShift D H y s x ≤ 2 * (l + l' + ‖w' - w‖) := by
  have c {a b x y : Space} (d : ‖a-x‖ ≤ l) (e : ‖b-y‖ ≤ l')
      (h : ‖y-x‖ ≤ ‖w'-w‖) : ‖b-a‖ ≤ l+l'+‖w'-w‖ := by
    rw [show b-a = -(a-x)+(b-y)+(y-x) by abel]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ e)) h)
    rwa [norm_neg]
  rw [two_mul]
  exact add_le_add (c a.front b.front (proj_fst (w'-w)))
    (c a.rear b.rear ((proj_fst (w'.2-w.2)).trans (proj_snd (w'-w))))

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
