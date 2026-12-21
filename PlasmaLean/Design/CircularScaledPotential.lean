/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledFamily
public import PlasmaLean.Design.CircularScaledInverse

/-! # Controlled potentials in the original angular coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def PotentialControl (F : Label) (W₀ : Angular) (s L E ω : ℝ) :=
  ∃ A Z : Angular, AnalyticOnNhd ℂ Z (strip s) ∧ slice Z = F ∧
    ∀ z ∈ strip s, dist (A z) z.1 ≤ E/2 ∧
      dist (Z z) (W₀ (A z,z.2)) ≤ (L^2+1+‖A z‖+(1+|ω|)*‖z.2‖)*E

theorem Controlled.potential {H V : Ham} {ω β s L E : ℝ} {W₀ : Angular}
    {g : TiltGraph H V (1/2) 2 ω β} (ctrl : Controlled g s L E Prod.fst W₀)
    (hs : 0 < s) (small : E/2 < s/8) (cap : E ≤ 1/2) :
    PotentialControl g.F W₀ (s/2) L E ω := by
  obtain ⟨X,W,ax,aw,rx,_,_,xa,fw,bd⟩ := ctrl
  have der (z) (hz : z ∈ strip s) :
      ‖fderiv ℂ X z - ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1/2 := by
    simpa only [dist_eq_norm,hasFDerivAt_fst.fderiv] using (bd z hz).2.2.1.trans cap
  obtain ⟨A,aa,ra,inv⟩ := scaled_inverse hs ax (fun z hz => (bd z hz).1) der small rx
  refine ⟨A,fun z => W (A z,z.2),?_,?_,?_⟩
  · intro z hz
    exact (aw _ (inv z hz).2.2).comp (f := fun z => (A z,z.2)) ((aa z hz).prod analyticAt_snd)
  · funext z
    let v := A (z.1,z.2)
    have ev : (v.re:ℂ) = v := Complex.ext rfl (ra z.1 z.2).symm
    have hx : slice X (v.re,z.2) = z.1 := by
      change (X ((v.re:ℂ),z.2)).re = _
      rw [ev]
      exact congrArg Complex.re (inv (z.1,z.2) (by simp [strip,half_pos hs])).1
    have ea : g.A z = v.re := by simpa only [hx,Prod.mk.eta] using xa (v.re,z.2)
    rw [fw,ea]
    change (W (v,z.2)).re = (W ((v.re:ℂ),z.2)).re
    rw [ev]
  · intro z hz
    exact ⟨(inv z hz).2.1,(bd _ (inv z hz).2.2).2.1⟩

end PlasmaLean.Circular.CoilControl.Newton
