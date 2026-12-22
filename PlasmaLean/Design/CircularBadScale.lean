/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellClock
public import PlasmaLean.Design.CircularStressRealized

/-! # Rescaling zero meridional circulation and field-line parametrizations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Stress
open scoped RealInnerProductSpace

variable {K : Map3} {B : Space → Space} {L l : ℝ} {S w : ℝ → ℝ → ℝ} {x : ℝ}

theorem zero_rescale (zero : ZeroPeriod K (L • B)) (pL : 0 < L) (l : ℝ) :
    ZeroPeriod K (l • B) := by
  intro u
  have eq := zero u
  simp only [Pi.smul_apply,real_inner_smul_left,intervalIntegral.integral_const_mul] at eq ⊢
  rw [(mul_eq_zero.mp eq).resolve_left pL.ne',mul_zero]

theorem field_rescale (tor : FieldTorus (L • B) S w x) (_pL : 0 < L) (pl : 0 < l) :
    FieldTorus (l • B) S w x := by
  refine {tor with flow := ?_}
  intro θ φ
  obtain ⟨c,hc⟩ := tor.flow θ φ
  refine ⟨c*L/l,?_⟩
  simp only [Pi.smul_apply,smul_smul,div_mul_cancel₀ _ pl.ne'] at hc ⊢
  exact hc

theorem field_line_tangent (tor : FieldTorus B S w x) (emb : EmbeddedTorus S w) :
    ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = B (torusMap S w y) := by
  rintro ⟨θ,φ⟩
  let p := fun t : ℝ => (θ + t*x,φ+t)
  have p0 : p 0 = (θ,φ) := by simp [p]
  have dp : HasDerivAt p (x,1) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).mul_const x).const_add θ).prodMk
      ((hasDerivAt_id' (0:ℝ)).const_add φ)
  obtain ⟨c,hc⟩ := tor.flow θ φ
  change HasDerivAt (torusMap S w ∘ p) (c • B (torusMap S w (θ,φ))) 0 at hc
  have d := ((emb.toPeriodicC2Torus.contDiff_torusMap.differentiable
    (by norm_num)) (p 0)).hasFDerivAt.comp_hasDerivAt 0 dp
  have e := d.unique hc
  rw [p0] at e
  have nz : c ≠ 0 := by
    intro h
    rw [h,zero_smul,← map_zero (fderiv ℝ (torusMap S w) (θ,φ))] at e
    have h1 := congrArg Prod.snd (emb.immersion _ e)
    simp at h1
  refine ⟨c⁻¹ • (x,1),?_⟩
  rw [map_smul,e,inv_smul_smul₀ nz]

end Persist

end PlasmaLean.Circular.Construction.Flow
