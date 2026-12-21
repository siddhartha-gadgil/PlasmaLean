/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Transport
public import PlasmaLean.Theory.Circular.Moment
public import PlasmaLean.Theory.Circular.Program
public import PlasmaLean.Theory.Circular.Adjoint

/-!
# Joint control for the concrete n = 3 rotating field

We use the adjoint integrated from t to the right mirror on the whole
arc. At cancellation the left and right primitives agree. Field-line
labels are changed by a constant linear map so the frame at s is identity.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Set Filter Real Rotation MeasureTheory
open scoped Topology

/-- Adjoint in physical (rather than flux-scaled) transverse units. -/
def row (θ t : ℝ) : Row :=
  ⟨adjoint θ t / √(2 - cos t), adjointQ θ t / √(2 - cos t)⟩

/-- Actual two-point transport in the low-frequency example. -/
abbrev low (s : ℝ) := physical 3 (5/2) omega s

/-- Quadratic action correction from a cubic potential. -/
def quadratic (θ s : ℝ) := Program.value θ (cubic (low s) (row θ))

/-- Averaged fourth-order action correction from a quintic potential. -/
def quartic (θ s : ℝ) := Program.value θ (quintic (low s) (row θ))

variable {θ s t : ℝ}

/-- Both response kernels are continuous on the closed angular interval. -/
theorem regular (ht : θ ∈ Ioo 0 π) (s : ℝ) (A B : ℝ) :
    ContinuousOn (cubic (low s) (row θ) A B) (Icc (-θ) θ) ∧
    ContinuousOn (quintic (low s) (row θ) A B) (Icc (-θ) θ) := by
  have hp : ContinuousOn (fun t => (row θ t).p) (Icc (-θ) θ) :=
    (continuous_adjoint ht).div (by fun_prop) fun t _ => (strength t).ne'
  have hq : ContinuousOn (fun t => (row θ t).q) (Icc (-θ) θ) :=
    (continuous_adjointQ ht).div (by fun_prop) fun t _ => (strength t).ne'
  have scale : Continuous (fun t => √(2 - cos s) / √(2 - cos t)) :=
    continuous_const.div (by fun_prop) fun t => (strength t).ne'
  have ha : Continuous (fun t => (low s t).a) := by
    simp only [low,physical,scaled,transfer,X,u,v]
    exact scale.mul (by fun_prop)
  have hb : Continuous (fun t => (low s t).b) := by
    simp only [low,physical,scaled,transfer,X,u,v]
    exact scale.mul (by fun_prop)
  have hc : Continuous (fun t => (low s t).c) := by
    simp only [low,physical,scaled,transfer,Y,u,v]
    exact scale.mul (by fun_prop)
  have hd : Continuous (fun t => (low s t).d) := by
    simp only [low,physical,scaled,transfer,Y,u,v]
    exact scale.mul (by fun_prop)
  have hr : Continuous (fun t => (low s t).r) := by unfold Frame.r; fun_prop
  have hi : Continuous (fun t => (low s t).i) := by unfold Frame.i; fun_prop
  have ha' : ContinuousOn (fun t => (low s t).a) (Icc (-θ) θ) := ha.continuousOn
  have hb' : ContinuousOn (fun t => (low s t).b) (Icc (-θ) θ) := hb.continuousOn
  have hc' : ContinuousOn (fun t => (low s t).c) (Icc (-θ) θ) := hc.continuousOn
  have hd' : ContinuousOn (fun t => (low s t).d) (Icc (-θ) θ) := hd.continuousOn
  constructor
  · unfold cubic Frame.pull
    fun_prop
  · unfold quintic
    fun_prop

private theorem pulses (ht : θ ∈ Ioo 0 π) (s : ℝ) (h : t ∈ Ioo (-θ) θ) :
    AtPulse θ t (cubic (low s) (row θ)) ∧ AtPulse θ t (quintic (low s) (row θ)) := by
  have hm := Icc_mem_nhds h.1 h.2
  refine ⟨⟨h, fun A B => ?_⟩, ⟨h,fun A B => ?_⟩⟩
  · have hc := (regular ht s A B).1
    exact ⟨hc.integrableOn_compact isCompact_Icc,hc.continuousAt hm⟩
  · have hc := (regular ht s A B).2
    exact ⟨hc.integrableOn_compact isCompact_Icc,hc.continuousAt hm⟩

private theorem usable (ht : θ ∈ Ioo 0 π) :
    ∃ s ∈ Ioo (-θ) θ, ∃ t ∈ Ioo (-θ) θ,
      0 < (row θ s).p^2+(row θ s).q^2 ∧ 0 < (row θ t).p^2+(row θ t).q^2 ∧
      0 < (low s t).r^2+(low s t).i^2 := by
  have hθ : -θ < θ := by linarith [ht.1]
  obtain ⟨s,hs,ps⟩ := ((show ∀ᶠ t in 𝓝[<] θ, t ∈ Ioo (-θ) θ from
    Ioo_mem_nhdsLT hθ).and (adjoint_pos ht)).exists
  have near : ∀ᶠ t in 𝓝 s, t ∈ Ioo (-θ) θ ∧ 0 < adjoint θ t :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hs.1 hs.2)).and
      (((continuous_adjoint ht).continuousAt (Icc_mem_nhds hs.1 hs.2)).eventually
        (lt_mem_nhds ps))
  have hw : omega ≠ 0 := irrational_omega.ne_zero
  obtain ⟨t,hn,ht',pt⟩ := ((nearby hw omega_sq (by norm_num) s).and_eventually near).exists
  have pos (x : ℝ) (hx : 0 < adjoint θ x) : 0 < (row θ x).p^2+(row θ x).q^2 :=
    add_pos_of_pos_of_nonneg (pow_pos (div_pos hx (strength x)) _) (sq_nonneg _)
  exact ⟨s,hs,t,ht',pos s ps,pos t pt,scaled_nc _
    (div_ne_zero (strength s).ne' (strength t).ne') hn⟩

/-- Joint selection of an interior zero, transverse coordinates and finite
programs. Uncontrolled higher-order coefficients may depend on the *entire*
earlier programs. The conclusions concern the specified integral response
model, without postulating a normal-form theorem for a physical return map. -/
theorem select_programs :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
      response 3 (5/2) omega 2 θ 1 0 = 0 ∧ response 3 (5/2) omega 2 θ 0 1 = 0 ∧
      ∀ (base : Quad) (mag : Program → ℝ) (bounce : Program → ℝ → ℝ),
        ∃ (p : Program) (k : ℝ) (q : Program),
          base + quadratic θ s p = ((-1,0,-1) : Quad) ∧
          (k = 0 ∨ k = 1) ∧ mag p + k * magneticSlope (5/2) omega ≠ 0 ∧
          bounce p k + quartic θ s q = 1 := by
  obtain ⟨θ,hθ,z₁,z₂⟩ := exists_low_frequency_zero
  obtain ⟨s,hs,t,ht,hp,hq,hn⟩ := usable hθ
  refine ⟨θ,hθ,s,hs,z₁,z₂,?_⟩
  intro base mag bounce
  have hw := irrational_omega.ne_zero
  have u : low s s = Frame.unit := physical_self hw omega_sq s
  obtain ⟨p,eq⟩ := Program.finite (quadratic_onto hθ.2 (pulses hθ s hs).1
    (pulses hθ s ht).1 hp hq u hn (((-1,0,-1) : Quad) - base))
  have pick : ∃ k : ℝ, (k = 0 ∨ k = 1) ∧ mag p + k * magneticSlope (5/2) omega ≠ 0 := by
    by_cases h : mag p = 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [h,zero_add,one_mul]
      unfold magneticSlope
      positivity
    · exact ⟨0, Or.inl rfl, by simpa⟩
  obtain ⟨k,hk,hm⟩ := pick
  obtain ⟨q,ev⟩ := Program.finite (fourth_onto hθ.2 (pulses hθ s ht).2 hq hn (1-bounce p k))
  refine ⟨p,k,q,?_,hk,hm,?_⟩
  · unfold quadratic
    rw [eq,add_sub_cancel]
  · unfold quartic
    rw [ev,add_sub_cancel]

end PlasmaLean.Circular.Control
