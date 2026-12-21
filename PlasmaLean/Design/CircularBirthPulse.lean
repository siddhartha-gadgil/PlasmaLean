/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularContractOrbit
public import PlasmaLean.Design.CircularMomentScale

/-! # Open sets of births with varying moment and uniform time control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

/-- A common open set of positions, parallel speeds and magnetic moments
for each sufficiently small inverse charge of either sign. -/
def BirthPulse (p : Poly) : Prop :=
  ∀ m r : ℝ, 0 < m → 0 < r → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∃ U : Set GCBirth, IsOpen U ∧ 0 < volume U ∧
      ∀ ε : ℝ, ε ≠ 0 → |ε| < η → ∀ b ∈ U,
        m/4 < b.2.2 ∧ b.2.2 < 4*m ∧
        (∃ γ, GCBirthOrbitOn (target p) m ε⁻¹ b γ (C/ε^2)) ∧
        ∀ t ∈ Icc 0 (C/ε^2), ∀ γ, GCBirthOrbitOn (target p) m ε⁻¹ b γ t →
          target p (γ t).1 ≠ 0 ∧ 0 < BstarPar m ε⁻¹ (target p) (γ t).2 (γ t).1 ∧
          ∃ s ∈ Ioo (-π) π, dist (γ t).1 (circle s) < r

private theorem scale_orbit {m r c C ε : ℝ} {x : Euclid3} {v : ℝ}
    (hm : 0 < m) (hc : 0 < c) (lt : c < 2) (cp : 0 < C) (_ne : ε ≠ 0)
    (h : TubeOrbit p 1 (m*c*ε)⁻¹ r (C/(m*c*ε)^2) (x,v,1)) :
    TubeOrbit p m ε⁻¹ r (C/(8*m^2)/ε^2) (x,c*v,m*c^2) := by
  have lim : C/(8*m^2)/ε^2 ≤ C/(m*c*ε)^2/c := by
    field_simp
    apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
    nlinarith [pow_lt_pow_left₀ lt hc.le (by norm_num : 3 ≠ 0)]
  obtain ⟨γ,hγ,hv⟩ := h
  have d := hγ.moment_scale hm hc
  refine ⟨_,⟨d.1,fun t ht => d.2 t (Icc_subset_Icc_right lim ht)⟩,?_⟩
  intro t ht
  exact hv (c*t) ⟨mul_nonneg hc.le ht.1,by
    rw [mul_comm]; exact (le_div_iff₀ hc).mp (ht.2.trans lim)⟩

private theorem open_births {U : Set (Euclid3 × ℝ)} (ho : IsOpen U) (vol : 0 < volume U)
    {m : ℝ} (hm : 0 < m) :
    ∃ V : Set GCBirth, IsOpen V ∧ 0 < volume V ∧ ∀ b ∈ V,
      ∃ x v c, (x,v) ∈ U ∧ (1:ℝ)/2 < c ∧ c < 2 ∧ b = (x,c*v,m*c^2) := by
  let c := fun b : GCBirth => √(b.2.2/m)
  let V := {b : GCBirth | c b ∈ Ioo (1/2) 2 ∧ (b.1,b.2.1/c b) ∈ U}
  have cc : Continuous c := by unfold c; fun_prop
  have op : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro b h
    have cp : 0 < c b := lt_trans (by norm_num) h.1.1
    have d : ContinuousAt (fun y : GCBirth => (y.1,y.2.1/c y)) b :=
      continuousAt_fst.prodMk (continuousAt_snd.fst.div cc.continuousAt cp.ne')
    exact inter_mem (cc.continuousAt.eventually (isOpen_Ioo.mem_nhds h.1))
      (d.eventually (ho.mem_nhds h.2))
  obtain ⟨⟨x,v⟩,hx⟩ := nonempty_of_measure_ne_zero vol.ne'
  have mem : (x,v,m) ∈ V := by
    have e : c (x,v,m) = 1 := by simp [c,hm.ne']
    change c (x,v,m) ∈ Ioo (1/2) 2 ∧ (x,v/c (x,v,m)) ∈ U
    rw [e,div_one]
    exact ⟨⟨by norm_num,by norm_num⟩,hx⟩
  refine ⟨V,op,op.measure_pos volume ⟨_,mem⟩,?_⟩
  intro b hb
  have cp : 0 < c b := lt_trans (by norm_num) hb.1.1
  have e : (c b)^2 = b.2.2/m := Real.sq_sqrt (Real.sqrt_pos.mp cp).le
  refine ⟨_,_,_,hb.2,hb.1.1,hb.1.2,?_⟩
  rw [mul_div_cancel₀ _ cp.ne',e,mul_div_cancel₀ _ hm.ne']

/-- Thickening the unit-moment result by the exact velocity scaling
preserves a common inverse-square time bound. -/
theorem birth_pulse (hh : IsHarmonic p) (pulse : PhysicalPulse p) : BirthPulse p := by
  intro m r hm hr
  obtain ⟨C,η,hC,hη,U,ho,vol,all⟩ := pulse r hr
  obtain ⟨V,op,pos,cover⟩ := open_births ho vol hm
  refine ⟨C/(8*m^2),η/(2*m),by positivity,by positivity,V,op,pos,?_⟩
  intro ε ne small b hb
  obtain ⟨x,v,c,mem,low,up,rfl⟩ := cover b hb
  have cp : 0 < c := by linarith
  have nz : m*c*ε ≠ 0 := by positivity
  have sm : |m*c*ε| < η := by
    rw [abs_mul,abs_of_pos (mul_pos hm cp)]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : m*c ≤ 2*m) (abs_nonneg ε)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp small)
  have orbit := scale_orbit hm cp up hC ne ((all _ nz sm _ mem).orbit hh nz)
  refine ⟨?_,?_,?_,fun t ht γ hγ => orbit.all hh ht hγ⟩
  · nlinarith [mul_lt_mul_of_pos_left (by nlinarith : (1:ℝ)/4 < c^2) hm]
  · nlinarith [mul_lt_mul_of_pos_left (by nlinarith : c^2 < 4) hm]
  obtain ⟨γ,d,_⟩ := orbit
  exact ⟨γ,d⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
