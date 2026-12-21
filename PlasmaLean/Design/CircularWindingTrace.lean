/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermTrace

/-! # Analytic traces with prescribed poloidal period and pressure jump -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

namespace MetricData
variable {g : MetricData} {t x r b : ℝ}

def Winding (g : MetricData) (t x r b : ℝ) (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x b) :=
  ∀ z, let p := G.mom z
       let q := fderiv ℝ G.F z (0,1)
       let v := g.a z*p + g.b z*q
       let w := g.b z*p + g.c z*q
       g.energy z p q = g.level t z ∧ r ≤ w ∧ fderiv ℝ G.A z (v,w) = x*w

theorem winding (hc : ∀ z, 0 < g.c z) (hr : 0 < r)
    (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x b)
    (inside : ∀ z, (z,G.mom z) ∈ g.safe t r) : g.Winding t x r b G := by
  intro z
  have bd : r^2 ≤ g.disc t z (G.mom z) := inside z
  have hd : 0 < g.disc t z (G.mom z) := lt_of_lt_of_le (by positivity) bd
  obtain ⟨en,w,v⟩ := g.energy_branch (hc z) hd
  have lo : r ≤ g.root t z (G.mom z) := by
    rw [root,← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt bd
  have hj : fderiv ℝ G.F z (0,1) = -g.H t z (G.mom z) := G.hj z
  dsimp only
  rw [hj,v,w]
  refine ⟨en,lo,?_⟩
  let W := g.root t z (G.mom z)
  let V := g.V t z (G.mom z)
  have eq : (W*V,W) = (W*V) • ((1,0) : ℝ × ℝ) + W • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  change fderiv ℝ G.A z (W*V,W) = x*W
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine Eq.trans ?_ (congrArg (fun a => a*W) (G.flow z))
  change W*V*_ + W*_ = (_ + V*_)*W
  ring

end MetricData

private theorem winding_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (a : ℝ × ℝ) (m : E) (h : ∀ q, f (q+a) = f q + m) (q : ℝ × ℝ) :
    fderiv ℝ f (q+a) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right,funext h,fderiv_add_const]

private theorem winding_periodic {K : ℝ × ℝ → Space} {F : ℝ × ℝ → ℝ} {m b : ℝ}
    (kx : ∀ x t, K (x+2*π,t) = K (x,t)) (kt : ∀ x t, K (x,t+2*π) = K (x,t))
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)+b) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m) :
    (∀ x t, surfaceGrad K F (x+2*π,t) = surfaceGrad K F (x,t)) ∧
    (∀ x t, surfaceGrad K F (x,t+2*π) = surfaceGrad K F (x,t)) := by
  have shift (a : ℝ × ℝ) (c : ℝ) (hK : ∀ q, K (q+a) = K q)
      (hF : ∀ q, F (q+a) = F q + c) (q : ℝ × ℝ) :
      surfaceGrad K F (q+a) = surfaceGrad K F q := by
    unfold surfaceGrad
    rw [winding_shift a 0 (fun q => (hK q).trans (add_zero _).symm),
      winding_shift a c hF]
  constructor
  · intro x t
    simpa using shift (2*π,0) b (by rintro ⟨x,t⟩; simp [kx]) (by rintro ⟨x,t⟩; simp [fx]) (x,t)
  intro x t
  simpa using shift (0,2*π) m (by rintro ⟨x,t⟩; simp [kt]) (by rintro ⟨x,t⟩; simp [ft]) (x,t)

structure WindingTrace (K B : Map3) (t x r b : ℝ) where
  F : Label
  A : Label
  X : Map3
  c : ℝ
  af : AnalyticOnNhd ℝ F univ
  aa : AnalyticOnNhd ℝ A univ
  ax : AnalyticOnNhd ℝ X univ
  fx : ∀ a u, F (a+2*π,u) = F (a,u)+2*π*b
  fu : ∀ a u, F (a,u+2*π) = F (a,u)+2*π*c
  px : ∀ a u, A (a+2*π,u) = A (a,u)+2*π
  pu : ∀ a u, A (a,u+2*π) = A (a,u)
  jac : ∀ z, fderiv ℝ A z (1,0) ∈ Icc (1/2) 2
  xa : ∀ a u, X (a+2*π,u) = X (a,u)
  xu : ∀ a u, X (a,u+2*π) = X (a,u)
  dual : ∀ z v, ⟪X z,fderiv ℝ K z v⟫ = fderiv ℝ F z v
  jump : ∀ z, ‖X z‖^2 = ‖B z‖^2 + 2*t
  flow : ∀ z, ∃ v w : ℝ, r ≤ w ∧ fderiv ℝ K z (v,w) = X z ∧ fderiv ℝ A z (v,w) = x*w

theorem WindingTrace.period {K B : Map3} {t x r b : ℝ}
    (a : WindingTrace K B t x r b) (L u : ℝ) :
    (∫ s in (0:ℝ)..2*π, ⟪L • a.X (s,u), fderiv ℝ K (s,u) (1,0)⟫) = L*(2*π*b) := by
  have cf : ContDiff ℝ 1 a.F := a.af.contDiff
  let g := fun s => L * a.F (s,u)
  have c : ContDiff ℝ 1 g := contDiff_const.mul (cf.comp (contDiff_id.prodMk contDiff_const))
  have eq : (fun s => ⟪L • a.X (s,u), fderiv ℝ K (s,u) (1,0)⟫) = deriv g := by
    funext s
    rw [real_inner_smul_left,a.dual]
    have d : HasDerivAt (fun t => (t,u)) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s u)
    exact (((cf.differentiable one_ne_zero (s,u)).hasFDerivAt.comp_hasDerivAt s d).const_mul L).deriv.symm
  have same := a.fx 0 u
  rw [zero_add] at same
  rw [eq,intervalIntegral.integral_deriv_eq_sub (fun x _ => c.differentiable one_ne_zero x)
    ((c.continuous_deriv le_rfl).intervalIntegrable _ _)]
  unfold g
  rw [same]
  ring

namespace ImmersedSeed
variable {K B : Map3} {ω : ℝ} (h : ImmersedSeed K B ω)

include h in
theorem realizeWithPotential {t x r b : ℝ} {G : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/2) 2 x b}
    (tr : (induced K B).Winding t x r b G) (af : AnalyticOnNhd ℝ G.F univ)
    (aa : AnalyticOnNhd ℝ G.A univ) : ∃ A : WindingTrace K B t x r b, A.F = G.F := by
  obtain ⟨px,pu⟩ := winding_periodic h.kx h.ku G.fa G.fu
  refine ⟨⟨G.F,G.A,surfaceGrad K G.F,G.c,af,aa,gradient_analytic h.ak af h.imm,
    G.fa,G.fu,G.pa,G.pu,G.bound,px,pu,fun z => (surfaceGrad_spec (h.imm z)).2,?_,?_⟩,rfl⟩
  · intro z
    rw [← induced_energy (B := B) G.F (h.imm z)]
    have e := (tr z).1
    simpa [MetricData.level,induced,real_inner_self_eq_norm_sq,TiltGraph.mom] using e
  · intro z
    exact ⟨_,_,(tr z).2.1,induced_gradient K B G.F z,(tr z).2.2⟩

include h in
theorem realizeWinding {t x r b : ℝ} {G : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/2) 2 x b}
    (tr : (induced K B).Winding t x r b G) (af : AnalyticOnNhd ℝ G.F univ)
    (aa : AnalyticOnNhd ℝ G.A univ) : Nonempty (WindingTrace K B t x r b) := by
  obtain ⟨A,_⟩ := h.realizeWithPotential tr af aa
  exact ⟨A⟩

end ImmersedSeed

end PlasmaLean.Circular.CoilControl.Newton
