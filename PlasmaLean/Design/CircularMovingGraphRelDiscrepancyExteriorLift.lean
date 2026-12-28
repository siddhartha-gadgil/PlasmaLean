/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateLaw
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExterior

/-! # Compatible L² representatives for the six-species source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species Metric RelFiber
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Rel.Transfer Rel.Kernel.Local.Reaction

abbrev Square := RelFiber.Fiber 2

def Same (u : Cell) (v : Square) := ⇑u =ᵐ[Species.μ] ⇑v

variable {u v : Cell} {U V : Square}
theorem Same.add (a : Same u U) (b : Same v V) : Same (u+v) (U+V) :=
  (Lp.coeFn_add ..).trans ((Filter.EventuallyEq.add a b).trans (Lp.coeFn_add ..).symm)

theorem Same.sub (a : Same u U) (b : Same v V) : Same (u-v) (U-V) :=
  (Lp.coeFn_sub ..).trans ((Filter.EventuallyEq.sub a b).trans (Lp.coeFn_sub ..).symm)

theorem Same.smul (a : Same u U) (r : ℝ) : Same (r • u) (r • U) := by
  filter_upwards [a,Lp.coeFn_smul r u,Lp.coeFn_smul r U] with y e i j
  simp [i,j,e]

theorem Same.clip_eq (a : Same u U) (M : ℝ) : Same (clip M u) (clip M U) := by
  filter_upwards [a,clip_ae M u,clip_ae M U] with y e i j
  simp [i,j,e]

theorem Same.transfer (a : Same u U) (b : Block) : Same (b.raw u) (b.raw U) := by
  have t : b.take u =ᵐ[Species.μ] b.take U := by
    filter_upwards [a.clip_eq b.M] with y e
    rw [Block.take,Block.take,e]
  have d : b.count u = b.count U := integral_congr_ae t
  rw [Block.raw,Block.raw,d]
  have h : Same (b.profile 1) (b.profile 2) := (b.profile_eq 1).trans (b.profile_eq 2).symm
  exact (h.smul _).sub ((b.loss_eq u).trans (t.trans (b.loss_eq U).symm))

theorem Same.fusion (a : Same u U) (P : Parameters) :
    Same (raw P (Or.inl rfl) u) (raw P (Or.inr rfl) U) := by
  have h (i : Fin 6) : feed P u i =ᵐ[cap] feed P U i :=
    ae_restrict_of_ae (species_ae (a.clip_eq P.A) i)
  have j (out : Outcome) : Rel.Kernel.Local.Reaction.density P out u = Rel.Kernel.Local.Reaction.density P out U := by
    rw [Rel.Kernel.Local.Reaction.density,Rel.Kernel.Local.Reaction.density,Rel.Kernel.Local.Reaction.law_eq out (h 0) (h 1),
      Rel.Kernel.Local.Reaction.law_eq out (u:=U) (P:=P) EventuallyEq.rfl EventuallyEq.rfl]
  apply (raw_ae P _ u).trans
  have je : Rel.Kernel.Local.Reaction.net P u = Rel.Kernel.Local.Reaction.net P U := by
    funext y
    simp only [Rel.Kernel.Local.Reaction.net,j]
  rw [je]
  exact (raw_ae P _ U).symm

def confined (L : ℝ) (u : Cell) := ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → u y = 0

theorem compare_one (L : ℝ) :
    ∃ c : ℝ≥0, ∀ {u v : Cell} {U V : Square}, Same u U → Same v V →
      confined L u → confined L v → ‖u-v‖ ≤ c * ‖U-V‖ := by
  let A := (univ : Set (Fin 6)) ×ˢ closedBall (0:Space) L
  have k : IsCompact A := isCompact_univ.prod (isCompact_closedBall ..)
  let g := indicatorConstLp 2 k.measurableSet (k.measure_lt_top (μ:=Species.μ)).ne (1:ℝ)
  refine ⟨‖g‖₊,?_⟩
  intro u v U V hu hv cu cv
  let d : Square := (Lp.memLp (U-V)).norm.toLp _
  have e : ‖u-v‖ = inner ℝ g d := by
    rw [L1.norm_eq_integral_norm,L2.inner_indicatorConstLp_eq_inner_setIntegral]
    simp only [Real.inner_apply,one_mul]
    rw [← integral_indicator k.measurableSet]
    apply integral_congr_ae
    filter_upwards [hu.sub hv,(Lp.memLp (U-V)).norm.coeFn_toLp,
      Lp.coeFn_sub u v,cu,cv] with y f j a b c
    by_cases h : y ∈ A
    · rw [indicator_of_mem h,f]
      exact j.symm
    rw [indicator_of_notMem h,a,Pi.sub_apply,b (fun l => h ⟨trivial,l⟩),
      c (fun l => h ⟨trivial,l⟩),sub_zero,norm_zero]
  have j : ‖d‖ ≤ ‖U-V‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp (U-V)).norm.coeFn_toLp] with y a
    change d y = _ at a
    rw [a,norm_norm]
  rw [e]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left j (norm_nonneg _))

def Lift (L : ℝ) (g : ℝ → Cell → Cell) :=
  ∃ k : ℝ, 0 ≤ k ∧ ∀ t : ℝ, ∀ {u v : Cell} {U V : Square}, Same u U → Same v V →
    confined L u → confined L v →
    ∃ a b : Square, Same (g t u) a ∧ Same (g t v) b ∧ ‖a-b‖ ≤ k*‖U-V‖

variable {L : ℝ} {g f : ℝ → Cell → Cell}

theorem Lift.add (a : Lift L g) (b : Lift L f) :
    Lift L (fun t u => g t u + f t u) := by
  obtain ⟨i,pi,d⟩ := a
  obtain ⟨j,pj,h⟩ := b
  refine ⟨i+j,add_nonneg pi pj,?_⟩
  intro t u v U V r s p q
  obtain ⟨x,y,hx,hy,m⟩ := d t r s p q
  obtain ⟨w,z,hw,hz,n⟩ := h t r s p q
  refine ⟨_,_,hx.add hw,hy.add hz,?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add m n)

theorem Lift.linear (L a : ℝ) : Lift L (fun _ u => a • u) := by
  refine ⟨‖a‖,norm_nonneg _,?_⟩
  intro t u v U V r s _ _
  exact ⟨_,_,r.smul a,s.smul a,by rw [← smul_sub,norm_smul]⟩

theorem Lift.weight (L : ℝ) {f : Cell → Cell} {F : Square → Square} {a : ℝ → Cell → ℝ}
    {k K : ℝ≥0} {b B : ℝ} (p : 0 ≤ B) (q : 0 ≤ b)
    (j : ∀ {u U}, Same u U → Same (f u) (F U))
    (m : LipschitzWith k F) (h : ∀ x, ‖F x‖ ≤ b)
    (n : ∀ t, LipschitzWith K (a t)) (r : ∀ t x, a t x ∈ Icc 0 B) :
    Lift L (fun t u => a t u • f u) := by
  obtain ⟨C,d⟩ := compare_one L
  refine ⟨B*k+K*C*b,by positivity,?_⟩
  intro t u v U V hu hv cu cv
  refine ⟨_,_,(j hu).smul (a t u),(j hv).smul (a t v),?_⟩
  have e : a t u • F U - a t v • F V =
      a t u • (F U - F V) + (a t u - a t v) • F V := by
    rw [smul_sub,sub_smul]
    abel
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (r t u).1]
  refine (add_le_add (mul_le_mul (r t u).2 (m.norm_sub_le U V) (norm_nonneg _) p)
    (mul_le_mul (((n t).norm_sub_le u v).trans
      (mul_le_mul_of_nonneg_left (d hu hv cu cv) K.coe_nonneg)) (h V) (norm_nonneg _)
      (by positivity))).trans_eq ?_
  ring

theorem Lift.gain (L : ℝ) {a : Block} (r : Rate a 1) : Lift L r.gain := by
  obtain ⟨_,h⟩ := a.raw_lip (p:=2) (Or.inr rfl)
  obtain ⟨B,p,f⟩ := a.raw_size (p:=2)
  exact (Lift.linear L r.max).add (Lift.weight L r.max.coe_nonneg p
    (fun j => j.transfer a) h f r.lip r.bound)

theorem Lift.collision (L : ℝ) (P : Parameters) (a : Activation 1) :
    Lift L (reaction P a) := by
  obtain ⟨_,h⟩ := raw_lip P (p:=2) (Or.inr rfl)
  obtain ⟨B,p,f⟩ := raw_bound P (p:=2) (Or.inr rfl)
  exact (Lift.linear L P.loss).add (Lift.weight L zero_le_one p
    (fun j => j.fusion P) h f a.lip a.bound)

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

theorem Lift.physical (L : ℝ) (s : Sensors) (b : Calibrated) (P : Parameters) :
    Lift L (combined P (s.theta b) (s.gain b P)) :=
  (Lift.collision L P (s.theta b)).add
    ((Lift.gain L (s.alphaRate b)).add
      ((Lift.gain L (s.coldRate b P)).add (Lift.gain L (s.hotRate b))))

theorem Lift.estimate (a : Lift L g) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ t : ℝ, ∀ {u v : Cell},
      MemLp (⇑u) 2 Species.μ → MemLp (⇑v) 2 Species.μ →
      confined L u → confined L v →
      Integrable (fun y => (g t u y - g t v y)^2) Species.μ ∧
      (∫ y, (g t u y - g t v y)^2 ∂Species.μ) ≤
        k * ∫ y, (u y - v y)^2 ∂Species.μ := by
  obtain ⟨k,p,h⟩ := a
  refine ⟨k^2,sq_nonneg _,?_⟩
  intro t u v m n r s
  obtain ⟨a,b,x,y,l⟩ := h t (u:=u) (v:=v) (U:=m.toLp _) (V:=n.toLp _)
    m.coeFn_toLp.symm n.coeFn_toLp.symm r s
  have e : (fun z => (a-b : Square) z ^ 2) =ᵐ[Species.μ]
      (fun z => (g t u z - g t v z)^2) := by
    filter_upwards [Lp.coeFn_sub a b,x,y] with z h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  refine ⟨(memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (a-b)) |>.congr e,?_⟩
  rw [← integral_congr_ae e,← fiber_two]
  refine (pow_le_pow_left₀ (norm_nonneg _) l 2).trans_eq ?_
  rw [mul_pow,fiber_two]
  apply congrArg (k^2 * ·)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (m.toLp _) (n.toLp _),m.coeFn_toLp,n.coeFn_toLp] with z i j d
  rw [i,Pi.sub_apply,j,d]
