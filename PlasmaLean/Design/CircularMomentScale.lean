/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.TrappedBirthBand

/-! # Scaling the parallel velocity, magnetic moment and time together -/

public section
namespace PlasmaLean.Contract
open Set PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn

variable {B : Space → Space} {x : Space} {m c ε v T : ℝ} {γ : ℝ → Space × ℝ}

theorem Bstar_moment_scale (B : Space → Space) (x : Space) (m c ε v : ℝ) :
    Bstar m ε⁻¹ B (c*v) x = Bstar 1 (m*c*ε)⁻¹ B v x := by
  rw [Bstar_eq_modField,Bstar_eq_modField,div_inv_eq_mul,div_inv_eq_mul]
  congr 1
  ring

theorem BstarPar_moment_scale (B : Space → Space) (x : Space) (m c ε v : ℝ) :
    BstarPar m ε⁻¹ B (c*v) x = BstarPar 1 (m*c*ε)⁻¹ B v x := by
  rw [BstarPar,BstarPar,Bstar_moment_scale]

theorem velocity_moment_scale (B : Space → Space) (x : Space) (c ε v : ℝ) (hm : 0 < m) :
    littlejohnVelocity B m ε⁻¹ (m*c^2) (x,c*v) =
      let q := littlejohnVelocity B 1 (m*c*ε)⁻¹ 1 (x,v)
      (c • q.1,c*(c*q.2)) := by
  simp only [littlejohnVelocity,BstarPar_moment_scale,Bstar_moment_scale,
    div_inv_eq_mul,one_mul,div_one,mul_div_cancel_left₀ _ hm.ne']
  apply Prod.ext
  · simp only [smul_add,smul_smul]
    congr 2 <;> ring
  · dsimp
    ring

theorem GCBirthOrbitOn.moment_scale
    (orb : GCBirthOrbitOn B 1 (m*c*ε)⁻¹ (x,v,1) γ T) (hm : 0 < m) (hc : 0 < c) :
    GCBirthOrbitOn B m ε⁻¹ (x,c*v,m*c^2) (fun t => ((γ (c*t)).1,c*(γ (c*t)).2)) (T/c) := by
  refine ⟨by simp [orb.1],?_⟩
  intro t ht
  have b : c*t ∈ Icc 0 T :=
    ⟨mul_nonneg hc.le ht.1,by rw [mul_comm]; exact (le_div_iff₀ hc).mp ht.2⟩
  have h := (orb.2 _ b).scomp t ((hasDerivAt_id' t).const_mul c)
  simp only [mul_one] at h
  rw [velocity_moment_scale _ _ _ _ _ hm]
  have y : HasDerivAt (γ ∘ (c * ·)) (c • littlejohnVelocity B 1 (m*c*ε)⁻¹ 1 (γ (c*t))) t := h
  have r : HasDerivAt (fun t => (γ (c*t)).2)
      (c*(littlejohnVelocity B 1 (m*c*ε)⁻¹ 1 (γ (c*t))).2) t := y.snd
  exact y.fst.prodMk (r.const_mul c)

theorem GCBirthOrbitOn.unit_scale
    (orb : GCBirthOrbitOn B 1 (c*ε)⁻¹ (x,v,1) γ T) (hc : 0 < c) :
    GCBirthOrbitOn B 1 ε⁻¹ (x,c*v,c^2) (fun t => ((γ (c*t)).1,c*(γ (c*t)).2)) (T/c) := by
  simpa only [one_mul] using GCBirthOrbitOn.moment_scale (ε := ε) (B := B)
    (γ := γ) (x := x) (v := v) (T := T) (by simpa only [one_mul] using orb) zero_lt_one hc

/-- Scaling preserves the mirror height and pitch. -/
theorem hamiltonian_moment_scale (B : Space → Space) (x : Space) (m c v : ℝ) :
    hamiltonian m (m*c^2) B x (c*v) = (m*c^2) * hamiltonian 1 1 B x v := by
  unfold hamiltonian
  ring

/-- Every partial orbit of a rescaled birth pulls back to a unit orbit. -/
theorem GCBirthOrbitOn.moment_unscale
    (orb : GCBirthOrbitOn B m ε⁻¹ (x,c*v,m*c^2) γ T) (hm : 0 < m) (hc : 0 < c) :
    GCBirthOrbitOn B 1 (m*c*ε)⁻¹ (x,v,1) (fun t => ((γ (t/c)).1,(γ (t/c)).2/c)) (c*T) := by
  refine ⟨by simp [orb.1,mul_div_cancel_left₀ _ hc.ne'],?_⟩
  intro t ht
  have b : t/c ∈ Icc 0 T :=
    ⟨div_nonneg ht.1 hc.le,(div_le_iff₀ hc).mpr (by rw [mul_comm]; exact ht.2)⟩
  let q := littlejohnVelocity B 1 (m*c*ε)⁻¹ 1 ((γ (t/c)).1,(γ (t/c)).2/c)
  have vel : littlejohnVelocity B m ε⁻¹ (m*c^2) (γ (t/c)) = (c • q.1,c*(c*q.2)) := by
    simpa only [q,mul_div_cancel₀ _ hc.ne',Prod.mk.eta] using
      velocity_moment_scale B (γ (t/c)).1 c ε ((γ (t/c)).2/c) hm
  have h : HasDerivAt γ (c • q.1,c*(c*q.2)) (t/c) := vel ▸ orb.2 _ b
  have y := h.scomp t ((hasDerivAt_id' t).div_const c)
  have y' : HasDerivAt (fun t => γ (t/c)) (q.1,c*q.2) t := by
    simpa [Prod.smul_mk,smul_smul,Function.comp_def,← mul_assoc,hc.ne'] using y
  have r : HasDerivAt (fun t => (γ (t/c)).2) (c*q.2) t := y'.snd
  have r' : HasDerivAt (fun t => (γ (t/c)).2/c) q.2 t := by
    simpa only [mul_div_cancel_left₀ _ hc.ne'] using r.div_const c
  exact y'.fst.prodMk r'

end PlasmaLean.Contract
