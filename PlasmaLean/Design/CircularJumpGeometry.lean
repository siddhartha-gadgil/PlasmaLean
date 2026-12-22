/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpData

/-! # Complex pressure equations from a straight magnetic potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open PlasmaLean.Circular.Construction.Flow
open Persist
open scoped RealInnerProductSpace

private theorem affine_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (a : ℝ × ℝ) (m : E) (h : ∀ q, f (q+a) = f q + m) (q : ℝ × ℝ) :
    fderiv ℝ f (q+a) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right,funext h,fderiv_add_const]

private theorem affine_periodic {K : ℝ × ℝ → Space} {F : ℝ × ℝ → ℝ} {m b : ℝ}
    (kx : ∀ x t, K (x+2*π,t) = K (x,t)) (kt : ∀ x t, K (x,t+2*π) = K (x,t))
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)+b) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m) :
    (∀ x t, surfaceGrad K F (x+2*π,t) = surfaceGrad K F (x,t)) ∧
    (∀ x t, surfaceGrad K F (x,t+2*π) = surfaceGrad K F (x,t)) := by
  have shift (a : ℝ × ℝ) (c : ℝ) (hK : ∀ q, K (q+a) = K q)
      (hF : ∀ q, F (q+a) = F q + c) (q : ℝ × ℝ) :
      surfaceGrad K F (q+a) = surfaceGrad K F q := by
    unfold surfaceGrad
    rw [affine_shift a 0 (fun q => (hK q).trans (add_zero _).symm),
      affine_shift a c hF]
  constructor
  · intro x t
    simpa using shift (2*π,0) b (by rintro ⟨x,t⟩; simp [kx]) (by rintro ⟨x,t⟩; simp [fx]) (x,t)
  intro x t
  simpa using shift (0,2*π) m (by rintro ⟨x,t⟩; simp [kt]) (by rintro ⟨x,t⟩; simp [ft]) (x,t)


namespace AffineSurface
variable {K B : Map3} {ω β : ℝ} (h : MarkedSeed K B ω β)
include h in
theorem pos (z) : 0 < (induced K B).e z := by
  obtain ⟨a,_,v⟩ := h.vel z
  apply real_inner_self_pos.mpr
  intro he
  have eq : (ω,1) = (0 : ℝ × ℝ) := h.imm z (by simpa [he] using v)
  simpa using congrArg Prod.snd eq

theorem flow (z) :
    let g := induced K B
    let p := fderiv ℝ h.F z (1,0)
    let q := fderiv ℝ h.F z (0,1)
    0 < g.b z*p + g.c z*q ∧ g.a z*p + g.b z*q = ω*(g.b z*p + g.c z*q) := by
  obtain ⟨a,ha,v⟩ := h.vel z
  have eq := (induced_velocity (h.imm z) v (h.pot z) ha).2
  change 0 < (components (induced K B) h.F z).2 ∧
    (components (induced K B) h.F z).1 = ω*(components (induced K B) h.F z).2
  rw [eq]
  exact ⟨by dsimp; positivity,by dsimp; ring⟩


include h in
theorem of_marked : Nonempty (AffineSurface (induced K B) ω β) := by
  let g := induced K B
  have ab' : AnalyticOnNhd ℝ B univ := h.gradient ▸ gradient_analytic h.ak h.af h.imm
  have period := affine_periodic h.kx h.ku h.fx h.fu
  rw [h.gradient] at period
  obtain ⟨x,u⟩ := induced_periodic h.kx h.ku period.1 period.2
  obtain ⟨c,d⟩ := induced_pos (B := B) h.imm
  have hol := induced_analytic h.ak ab' h.imm
  have en (z) : g.energy z (fderiv ℝ h.F z (1,0)) (fderiv ℝ h.F z (0,1)) = g.e z := by
    unfold g
    rw [induced_energy _ (h.imm z),h.gradient]
    exact (real_inner_self_eq_norm_sq _).symm
  have ex (F) (h : F ∈ ({g.a,g.b,g.c,g.e} : Set Label)) :=
    periodic_complexification F (hol F h) (x F h) (u F h)
  obtain ⟨A,ea,ax,au,ha⟩ := ex g.a (by simp)
  obtain ⟨B,eb,bx,bu,hb⟩ := ex g.b (by simp)
  obtain ⟨C,ec,cx,cu,hc⟩ := ex g.c (by simp)
  obtain ⟨E,ee,ex',eu,he⟩ := ex g.e (by simp)
  let f : ComplexMetric := ⟨A,B,C,E⟩
  obtain ⟨l,s,ps,sm,re,id,zero,eq⟩ := affine_lift h.af h.fx h.fu
  have sl : slice l.W = h.F := by
    funext z
    change (l.W (embedPoint z)).re = h.F z
    rw [eq,Complex.ofReal_re]
  refine ⟨⟨g.regular_of_periodic hol x u c d (pos h),f,
    fun z => ⟨ea z,eb z,ec z,ee z⟩,⟨?_⟩,?_,l,s,ps,sm,re,id,zero,
    fun z => fderiv ℝ h.F z (1,0),fun z => fderiv ℝ h.F z (0,1),?_,?_,
    en,fun z => (flow h z).1,fun z => (flow h z).2⟩⟩
  · intro F h x y
    simp only [f,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨ax x y,au x y⟩
    · exact ⟨bx x y,bu x y⟩
    · exact ⟨cx x y,cu x y⟩
    · exact ⟨ex' x y,eu x y⟩
  · intro z F h
    simp only [f,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ha z
    · exact hb z
    · exact hc z
    · exact he z
  · intro z
    apply Complex.ext
    · simp [← sl,slice_deriv ps sm.w,Labels.state,readState,embedPoint]
    · exact (Labels.derivatives_real ps sm re z).2.2.2.2
  · intro z
    apply Complex.ext
    · simp [← sl,slice_deriv ps sm.w,Labels.state,readState,embedPoint]
    · exact (Labels.derivatives_real ps sm re z).2.2.2.1

include h in
theorem realizeWithLabels {t x r b : ℝ} {G : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/2) 2 x b}
    (tr : (induced K B).Winding t x r b G) (af : AnalyticOnNhd ℝ G.F univ)
    (aa : AnalyticOnNhd ℝ G.A univ) : ∃ A : WindingTrace K B t x r b, A.F = G.F ∧ A.A = G.A := by
  obtain ⟨px,pu⟩ := affine_periodic h.kx h.ku G.fa G.fu
  refine ⟨⟨G.F,G.A,surfaceGrad K G.F,G.c,af,aa,gradient_analytic h.ak af h.imm,
    G.fa,G.fu,G.pa,G.pu,G.bound,px,pu,fun z => (surfaceGrad_spec (h.imm z)).2,?_,?_⟩,rfl,rfl⟩
  · intro z
    rw [← induced_energy (B := B) G.F (h.imm z)]
    have e := (tr z).1
    simpa [MetricData.level,induced,real_inner_self_eq_norm_sq,TiltGraph.mom] using e
  · intro z
    exact ⟨_,_,(tr z).2.1,induced_gradient K B G.F z,(tr z).2.2⟩

include h in
theorem realizeWithPotential {t x r b : ℝ} {G : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/2) 2 x b}
    (tr : (induced K B).Winding t x r b G) (af : AnalyticOnNhd ℝ G.F univ)
    (aa : AnalyticOnNhd ℝ G.A univ) : ∃ A : WindingTrace K B t x r b, A.F = G.F := by
  obtain ⟨A,e,_⟩ := realizeWithLabels h tr af aa
  exact ⟨A,e⟩

end AffineSurface

end PlasmaLean.Circular.CoilControl.Newton
