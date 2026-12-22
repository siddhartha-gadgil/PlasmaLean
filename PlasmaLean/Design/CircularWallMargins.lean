/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeData

/-! # Simultaneous margins for translated canonical trials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



open Filter Topology

private theorem margin_eventually {f : ℝ → ℝ} {t : ℝ}
    (c : Continuous f) (h : f 0 < t) : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < t :=
  (c.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem wall_margins {M ε σ J R l τ K L : ℝ}
    (_hm : 2 ≤ M) (pe : 0 < ε) (_se : ε ≤ 1/4) (ps : 0 < σ) (_pj : 0 ≤ J)
    (pr : 0 < R) (pl : 0 < l) (pt : 0 < τ) (_hk : 1 ≤ K) (_hl : 1 ≤ L) :
    ∃ d H : ℝ, 0 < d ∧ 0 < H ∧ 2*d ≤ ε ∧ 3*d ≤ R ∧ H ≤ d ∧ 2*π*H ≤ d ∧
      H+d < l ∧ H+d < τ ∧ wallMove M L*J*(3*d) ≤ σ^42/2^44 ∧
      (let e := (M+J*R+1)*H+M*(2*π*H)
       wallError M K J*e ≤ σ^42/2^44 ∧ wallMove M K*e ≤ d*σ^22/2) := by
  have bound : 0 < σ^42/2^44 := by positivity
  have ds : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ 2*d < ε ∧ 3*d < R ∧ d < l ∧ d < τ ∧
      wallMove M L*J*(3*d) < σ^42/2^44 := by
    refine eventually_mem_nhdsWithin.and ((margin_eventually (by fun_prop)
      (by simpa using pe)).and ((margin_eventually (by fun_prop) (by simpa using pr)).and
      ((margin_eventually continuous_id pl).and ((margin_eventually continuous_id pt).and
      (margin_eventually (by fun_prop) (by simpa using bound))))))
  obtain ⟨d,pd,de,dr,dl,dt,move⟩ := ds.exists
  let E := fun H : ℝ => (M+J*R+1)*H+M*(2*π*H)
  have hs : ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H ∧ H < d ∧ 2*π*H < d ∧ H+d < l ∧ H+d < τ ∧
      wallError M K J*E H < σ^42/2^44 ∧ wallMove M K*E H < d*σ^22/2 := by
    refine eventually_mem_nhdsWithin.and ((margin_eventually continuous_id pd).and
      ((margin_eventually (by fun_prop) (by simpa using pd)).and
      ((margin_eventually (by fun_prop) (by simpa using dl)).and
      ((margin_eventually (by fun_prop) (by simpa using dt)).and
      ((margin_eventually (by unfold E; fun_prop) (by simpa [E] using bound)).and
      (margin_eventually (by unfold E; fun_prop) (by simp [E]; positivity)))))))
  obtain ⟨H,ph,hd,hd',lh,th,err,mv⟩ := hs.exists
  exact ⟨d,H,pd,ph,de.le,dr.le,hd.le,hd'.le,lh,th,move.le,err.le,mv.le⟩

end PlasmaLean.Circular.Construction.Flow.RotationSeries
