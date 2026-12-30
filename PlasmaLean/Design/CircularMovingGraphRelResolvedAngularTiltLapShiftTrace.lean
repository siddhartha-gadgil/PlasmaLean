/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftChange
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftJoint

/-! # Fixed-direction impulse for the entire interval of admissible shifts -/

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

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

theorem fixed_slice {φ : ℝ → Ray → Weight}
    (u : ∀ i, Continuous (fun z : (ℝ × Ray) × ℝ × Point => φ z.1.1 z.1.2 i z.2))
    (w : Ray) (i : Fin 6) :
    Continuous (fun z : ℝ × ℝ × Point => φ z.1 w i z.2) := by
  let α := fun z : ℝ × ℝ × Point => ((z.1,w),z.2)
  have j : Continuous α := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  exact (u i).comp j

include r

theorem due_derivative (a : Regular b) (c : ContDiff ℝ 1 K) (t ξ : ℝ) (w : Ray)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun u => moment (pull m b K t u w) s (f s)) (due m b K f t ξ w s) ξ := by
  obtain ⟨C,cp,sup⟩ := r.support
  exact moment_derivative (φ:=fun v => pull m b K t v w)
    (ψ:=fun v => debit m b K t v w)
    (fun v => (flux_family pm a c.continuous (t-v) v).fixed w)
    (fixed_slice (φ:=debit m b K t) (joint_debit pm a c t) w)
    (fun v => pull_derivative a c m t v w)
    cp ((sup _ hs).mono fun _ j l => (j l).1) ξ

theorem full_shift (a : Regular b) (c : ContDiff ℝ 1 K) (ht : t ∈ Icc 0 T)
    (w : Ray) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (∫ u in (0:ℝ)..(t-s), due m b K f t u w s) = -moment (pull m b K t 0 w) s (f s) := by
  have bnd : MapsTo (fun u => (u,w,s)) (uIcc 0 (t-s)) (Icc 0 t ×ˢ univ ×ˢ Icc 0 t) := by
    rw [uIcc_of_le (sub_nonneg.mpr hs.2)]
    exact fun _ h => ⟨⟨h.1,h.2.trans (sub_le_self _ hs.1)⟩,mem_univ _,hs⟩
  have i : IntervalIntegrable (fun u => due m b K f t u w s) volume 0 (t-s) :=
    (ContinuousOn.comp (due_joint r a c ht)
      (continuous_id.prodMk continuous_const).continuousOn bnd).intervalIntegrable
  have e : moment (pull m b K t (t-s) w) s (f s) = 0 := by
    simp [moment,eval,pull,rayTest]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => due_derivative r a c t x w ⟨hs.1,hs.2.trans ht.2⟩) i,e,zero_sub]

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
