/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorRadial

/-! # Poloidal winding through deformations of the launch section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

/-- A section loop turns positively once around the magnetic axis. -/
def Winds (Y : ℝ → Plane) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ x, θ (x+2*π) = θ x + 2*π) ∧
    ∀ x, ∃ r : ℝ, 0 < r ∧ (⟨(Y x).1,(Y x).2⟩ : ℂ) =
      (r:ℂ)*Complex.exp (θ x*Complex.I)

theorem Winds.deform {G : Plane → Plane} (cg : Continuous G)
    (rep : ∀ x t, G (x+2*π,t) = G (x,t)) (off : ∀ q, G q ≠ 0)
    (w : Winds (fun x => G (x,0))) (t : ℝ) : Winds (fun x => G (x,t)) := by
  obtain ⟨θ,ct,wind,polar⟩ := w
  let g : Plane → ℂ := fun q => ⟨(G q).1,(G q).2⟩
  have cf : Continuous g := Complex.continuous_ofReal.comp cg.fst |>.add
    ((Complex.continuous_ofReal.comp cg.snd).mul continuous_const) |>.congr
      (fun q => Complex.re_add_im (g q))
  have ne (q) : g q ≠ 0 := fun e => off q (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))
  obtain ⟨A,ca,pa⟩ := exists_angle_lift (g := g) cf ne
  obtain ⟨n,shift⟩ := exists_int_shift ca ne pa (2*π,0)
    (by rintro ⟨x,y⟩; simp [g,rep])
  have int (q : ℝ × ℝ) : ∃ k : ℤ, (A (q.1,0)-θ q.1)/(2*π) = k := by
    obtain ⟨r,hr,e⟩ := polar q.1
    have v : g (q.1,0) = (r:ℂ)*Complex.exp (θ q.1*Complex.I) := e
    have nr : ‖g (q.1,0)‖ = r := by
      rw [v,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hr,mul_one]
    obtain ⟨k,hk⟩ := exists_int_of_polar_eq (a := θ q.1) (ne (q.1,0))
      (by rw [nr]; exact v) (pa (q.1,0)) rfl
    exact ⟨k,by rw [hk,add_sub_cancel_left,mul_div_cancel_right₀ _ two_pi_pos.ne']⟩
  have e := const_of_int_valued (F := fun q => (A (q.1,0)-θ q.1)/(2*π))
    (by fun_prop) int (2*π,0) (0,0)
  have eq := (div_left_inj₀ two_pi_pos.ne').mp e
  have s := shift (0,0)
  have u := wind 0
  change A (0+2*π,0+0) = _ at s
  simp only [zero_add] at s u eq
  have wn : (n:ℝ)*(2*π) = 2*π := by linarith

  exact ⟨fun x => A (x,t),by fun_prop,fun x => by simpa [wn] using shift (x,t),
    fun x => ⟨_,norm_pos_iff.mpr (ne (x,t)),pa (x,t)⟩⟩

theorem Winds.reparam {Y : ℝ → Plane} (w : Winds Y) {u : ℝ → ℝ} (cu : Continuous u)
    (du : ∀ x, u (x+2*π) = u x + 2*π) : Winds (Y ∘ u) := by
  obtain ⟨θ,c,p,h⟩ := w
  exact ⟨θ ∘ u,c.comp cu,fun x => by simp only [Function.comp_apply,du,p],fun x => h _⟩

def sectionPoint (R z : ℝ → ℝ → ℝ) (φ x : ℝ) : Plane := (R x φ - 1,z x φ)

theorem section_at_zero {R z : ℝ → ℝ → ℝ} {Y : ℝ → Plane}
    (e : ∀ x, torusMap R z (x,0) = point (0,Y (-x))) :
    sectionPoint R z 0 = fun x => Y (-x) := by
  funext x
  apply Prod.ext
  · have h := congrArg (fun p : Space => p 0) (e x)
    simp [torusMap,cylPoint,point,Axis.position,circle,coordVec] at h
    simp [sectionPoint,h]
  · simpa [sectionPoint,torusMap,cylPoint,point,Axis.position,circle,coordVec] using
      congrArg (fun p : Space => p 2) (e x)

namespace InteriorSeed
variable {p : Poly} (s : InteriorSeed p)

theorem reference_winds : Winds (fun x => s.d.Z (-x)) := by
  rw [← section_at_zero (central_zero s.d s.launch)]
  obtain ⟨Θ,a⟩ := s.tor.2.2.2.2.2.2.1
  refine ⟨fun x => Θ x 0,a.continuous.comp (continuous_id.prodMk continuous_const),
    fun x => a.wind_θ x 0,?_⟩
  intro x
  obtain ⟨r,pr,h,k⟩ := a.polar x 0
  rw [sub_zero] at k
  refine ⟨r,pr,?_⟩
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext <;> simp [sectionPoint,-Complex.ofReal_cos,-Complex.ofReal_sin,h,k]

theorem central_winds {u : ℝ → ℝ} (cu : Continuous u)
    (du : ∀ x, u (x+2*π) = u x + 2*π) :
    Winds (fun x => s.d.chart.C (u (-x),s.f (u (-x)))) := by
  obtain ⟨_,_,_,_,g,α,ins,_,phase,_⟩ := phased s.d
  let h := fun x => -(g.H.symm (u (-x)) + α)
  have ch : Continuous h := by unfold h; fun_prop
  have dh (x) : h (x+2*π) = h x + 2*π := by
    have e : g.H.symm (u (-(x+2*π))) + 2*π = g.H.symm (u (-x)) := by
      apply g.H.injective
      rw [g.degree,g.H.apply_symm_apply,g.H.apply_symm_apply,← du,show -(x+2*π)+2*π = -x by ring]
    unfold h
    linarith
  have eq : (fun x => s.d.chart.C (u (-x),s.f (u (-x)))) =
      (fun x => s.d.Z (-x)) ∘ h := by
    funext x
    have e := (profile s.d s.rad s.pf s.eq s.ins).2 _ (ins (g.H.symm (u (-x))))
      ⟨_,(phase _).symm⟩
    change _ = s.d.Z (- -(g.H.symm (u (-x)) + α))
    rw [neg_neg,← phase]
    have z : (g.X (g.H.symm (u (-x)))).1 = u (-x) := g.H.apply_symm_apply _
    rw [z] at e
    exact congrArg s.d.chart.C (Prod.ext z e).symm
  rw [eq]
  exact s.reference_winds.reparam ch dh

/-- Straightening vertically in the twist chart does not cross the axis, since
every point of the entire launch band travels inside the protected collar. -/
theorem curve_winds {B : Space → Space} (dyn : s.Dynamics B)
    (off : ∀ x ∈ s.collar, 0 < infDist x mirrorAxis)
    {Y : ℝ → Plane} (cy : Continuous Y)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band s.f s.r) :
    Winds (fun x => s.d.chart.C (Y (-x))) := by
  let r := fun t : ℝ => min 1 (max 0 t)
  let G := fun q : Plane => ((Y q.1).1,s.f (Y q.1).1 + r q.2*((Y q.1).2-s.f (Y q.1).1))
  have cf := s.af.continuous
  have cg : Continuous G := by unfold G r; fun_prop
  have m (q) : G q ∈ band s.f s.r := by
    have lo : 0 ≤ r q.2 := le_min zero_le_one (le_max_left _ _)
    have hi : r q.2 ≤ 1 := min_le_left _ _
    simp only [G,band,mem_ofPred_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg lo]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans_lt (my _)
  let W := fun q : Plane => s.d.chart.C (G (-q.1,q.2))
  obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
  have cw : Continuous W := continuous_iff_continuousAt.mpr fun q =>
    (chart _ (s.ins (m (-q.1,q.2)))).1.continuousAt.comp
      (f := fun q : Plane => G (-q.1,q.2)) (by fun_prop)
  have per (x t) : W (x+2*π,t) = W (x,t) := by
    have e (u : ℝ) : G (u+2*π,t) = G (u,t) + ((2*π,0):Plane) := by
      simp [G,dy,s.pf (Y u).1]
    have h := e (-(x+2*π))
    rw [show -(x+2*π)+2*π = -x by ring] at h
    simp only [W,h,(chart_periodic s.d _).1]
  have ne (q) : W q ≠ 0 := by
    have h := (ends (dyn.2.2.2.1 _ (m (-q.1,q.2))).1).1.1
    have pos := off _ (thickening_subset_cthickening _ _ h)
    intro e
    change 0 < infDist (point (0,W q)) mirrorAxis at pos
    simp [e,point,Axis.position,circle_zero_distance] at pos
  have ref : Winds (fun x => W (x,0)) := by
    simpa [W,G,r] using s.central_winds cy.fst (fun x => by rw [dy]; rfl)
  simpa [W,G,r] using Winds.deform cw per ne ref 1

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
