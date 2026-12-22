/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCompare

/-! # Continuous dependence of the two translation constants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem wall_continuity {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
    (pe' : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε γ s ≤ 1/4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {P : Angles → Angles} {Z X : ℂ → Angles} {v : Angles}
      {Ω b d J R σ : ℝ}, s < b → 0 < σ → σ ≤ 1 → 0 < d → 3*d ≤ R →
      wallMove M L*J*(3*d) ≤ σ^42/2^44 →
      WallTrial P Z X v Ω (b+6*σ+6*σ) d 0 →
      (∃ B, CanonicalData P X Ω (b+6*σ+6*σ) M ε B J R) →
      ∀ {ι : Type} {l : Filter ι} {w u : ι → Angles} {ω : ι → ℝ},
        Tendsto w l (𝓝 0) → Tendsto ω l (𝓝 Ω) →
        (∀ᶠ i in l, RealPair (w i) ∧
          (∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor (ω i) k‖) ∧
          Irrational (ω i/(2*π)) ∧
          (∃ Y, WallTrial P (fun t => Z t+w i) Y (u i) (ω i) (b+6*σ+6*σ) d 0) ∧
          ∀ A q t E, b+6*σ ≤ t → t ≤ b+6*σ+6*σ →
            WallTrial P (fun t => Z t+w i) A q (ω i) t (2*d) E →
            ∃ B, CanonicalData P A (ω i) t M ε B J R) → Tendsto u l (𝓝 v) := by
  obtain ⟨K,L,hk,hl,compare⟩ := wall_compare hm pg pe' sm ps us small
  refine ⟨L,hl,?_⟩
  intro P Z X v Ω b d J R σ ls p one pd fit tiny x data ι l w u ω hw ho all
  have pr : 0 < R := by linarith
  let e := fun i => (M+J*R+1)*‖w i‖+M*|ω i-Ω|
  have he : Tendsto e l (𝓝 0) := by
    simpa [e] using (hw.norm.const_mul (M+J*R+1)).add (((ho.sub_const Ω).abs).const_mul M)
  refine Metric.tendsto_nhds.mpr ?_
  intro τ pt
  obtain ⟨a,pa,small'⟩ := exists_between (lt_min pd pt)
  obtain ⟨ad,at'⟩ := lt_min_iff.mp small'
  have h₁ := (he.const_mul (wallError M K J)).eventually
    (gt_mem_nhds (show wallError M K J*0 < σ^42/2^44 by rw [mul_zero]; positivity))
  have h₂ := (he.const_mul (wallMove M K)).eventually
    (gt_mem_nhds (show wallMove M K*0 < a*σ^22/2 by rw [mul_zero]; positivity))
  filter_upwards [all,hw.norm.eventually (gt_mem_nhds (by simpa using pr : ‖(0:Angles)‖ < R)),
    h₁,h₂] with i hi hi' err mv
  obtain ⟨rw',lb,irr,⟨Y,y⟩,uniform⟩ := hi
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (compare lb irr x y data uniform rw' hi'.le ls p one pa ad.le fit tiny
    err.le mv.le).1 at'

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
