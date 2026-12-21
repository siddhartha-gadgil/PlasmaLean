/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.DriftHorizon

/-! # Characteristic equation on a fixed-energy phase cylinder

The label area form is signed. The remaining two-form is the exterior
derivative of the phase and label coefficients at fixed energy. -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Real Filter Topology

local notation "Label" => ℝ × ℝ
variable (B : ℝ × ℝ × Label → ℝ) (Q : ℝ × ℝ × Label → Label →L[ℝ] ℝ) (ρ : Label → ℝ)

/-- The skew form on the energy shell, evaluated on two tangent vectors.
The zero slot in each derivative holds energy fixed. -/
def phaseSkew (ε : ℝ) (x : ℝ × ℝ × Label) (v w : ℝ × Label) : ℝ :=
  ρ x.2.2 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
    ε * (fderiv ℝ B x (v.1,0,v.2)*w.1 - fderiv ℝ B x (w.1,0,w.2)*v.1 +
      fderiv ℝ Q x (v.1,0,v.2) w.2 - fderiv ℝ Q x (w.1,0,w.2) v.2)

private theorem split_form (x : ℝ × ℝ × Label) (s : ℝ) (v : Label) :
    fderiv ℝ Q x (s,0,v) = s • fderiv ℝ Q x (1,0) + v.1 • fderiv ℝ Q x (0,0,(1,0)) +
      v.2 • fderiv ℝ Q x (0,0,(0,1)) := by
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  congr 1
  ext <;> simp

private theorem split_vector (L : Label →L[ℝ] ℝ) (v : Label) :
    L v = v.1 * L (1,0) + v.2 * L (0,1) := by
  have e : v = v.1 • ((1,0) : Label) + v.2 • ((0,1) : Label) := by ext <;> simp
  conv => lhs; rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

private theorem phaseSkew_eq (ε : ℝ) (x : ℝ × ℝ × Label) (v w : ℝ × Label) :
    phaseSkew B Q ρ ε x v w =
      (ρ x.2.2 + ε * phaseCurl Q x)*(v.2.1*w.2.2 - v.2.2*w.2.1) +
      ε * (phaseForce B Q x v.2*w.1 - phaseForce B Q x w.2*v.1) := by
  have e (t : ℝ) (z : Label) : fderiv ℝ B x (t,0,z) =
      t * fderiv ℝ B x (1,0) + fderiv ℝ B x (0,0,z) := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  unfold phaseSkew phaseCurl phaseForce
  rw [e v.1 v.2,e w.1 w.2,split_form Q x v.1 v.2,split_form Q x w.1 w.2]
  simp only [add_apply,smul_apply,smul_eq_mul,
    sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
  rw [split_vector (fderiv ℝ Q x (0,0,(1,0))) w.2,
    split_vector (fderiv ℝ Q x (0,0,(0,1))) w.2,
    split_vector (fderiv ℝ Q x (0,0,(1,0))) v.2,
    split_vector (fderiv ℝ Q x (0,0,(0,1))) v.2]
  ring

/-- The phase-normalized vector lies in the kernel of the skew form. -/
theorem phase_characteristic (ε : ℝ) (x : ℝ × ℝ × Label)
    (nz : ρ x.2.2 + ε * phaseCurl Q x ≠ 0) (w : ℝ × Label) :
    phaseSkew B Q ρ ε x (1,ε • phaseSlope B Q ρ (x.1,ε,x.2)) w = 0 := by
  rw [phaseSkew_eq,split_vector (phaseForce B Q x),split_vector (phaseForce B Q x) w.2]
  simp only [phaseSlope,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  ring

variable {Q ρ} {a : ℝ}

/-- No pole occurs, uniformly through a full phase cycle. -/
theorem phase_regular
    (cq : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n Q (u,a,0))
    (cr : ContinuousAt ρ 0) (hr : ρ 0 ≠ 0) :
    ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:Label)), ∀ u ∈ Icc 0 (2*π),
      ρ p.2.2 + p.1 * phaseCurl Q (u,p.2) ≠ 0 := by
  apply moving_interval (z := ((0:ℝ),a,(0:Label))) (l := fun _ => 0) (r := fun _ => 2*π)
    (P := fun q => ρ q.2.2.2 + q.2.1 * phaseCurl Q (q.1,q.2.2) ≠ 0)
    (by positivity) continuousAt_const continuousAt_const
  intro u hu
  have dc : ContinuousAt (phaseCurl Q) (u,a,0) := by
    have dq := (cq u hu 1).continuousAt_fderiv (by simp)
    exact ((dq.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((dq.clm_apply continuousAt_const).clm_apply continuousAt_const)
  let z : ℝ × ℝ × ℝ × Label := (u,0,a,0)
  have c := (cr.comp (x := z) (f := fun q => q.2.2.2) (by fun_prop)).add
    (continuousAt_snd.fst.mul (dc.comp (x := z) (f := fun q => (q.1,q.2.2)) (by fun_prop)))
  exact c.eventually_ne (by simpa [z] using hr)

end PlasmaLean.Circular
