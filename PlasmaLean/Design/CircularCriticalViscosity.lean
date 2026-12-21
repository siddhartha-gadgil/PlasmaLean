/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCriticalAnchor
public import PlasmaLean.Design.CircularPeriodicBump
public import PlasmaLean.Design.CircularLowerTest
public import PlasmaLean.Design.CircularUpperTest

/-! # Periodic viscosity solutions at the maximal increment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}

/-- The dual eikonal equation in test-function form, on the entire cover. -/
def ViscosityEikonal (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (F : ℝ × ℝ → ℝ) : Prop :=
  Continuous F ∧ ∀ (q : ℝ × ℝ) (G : ℝ × ℝ → ℝ), DifferentiableAt ℝ G q → G q = F q →
    ((∀ᶠ x in 𝓝 q, F x ≤ G x) → ∀ v, fderiv ℝ G q v ≤ ‖A q v‖) ∧
    ((∀ᶠ x in 𝓝 q, G x ≤ F x) → ∃ v, v ≠ 0 ∧ ‖A q v‖ ≤ fderiv ℝ G q v)

private theorem critical_lower (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (h : PeriodLift A m F) (cl : IsClosed S) (crit : ∀ x ∈ S, CriticalAnchor A m x)
    (env : GreatestBelow A S H F)
    {G : ℝ × ℝ → ℝ} (dg : DifferentiableAt ℝ G q) (touch : G q = F q)
    (below : ∀ᶠ x in 𝓝 q, G x ≤ F x) :
    ∃ v, v ≠ 0 ∧ ‖A q v‖ ≤ fderiv ℝ G q v := by
  classical
  by_contra! strict
  have rad : ∃ ε : ℝ, 0 < ε ∧ (q ∉ S → Metric.ball q ε ⊆ Sᶜ) := by
    by_cases hq : q ∈ S
    · exact ⟨1,one_pos,fun nh => (nh hq).elim⟩
    obtain ⟨ε,p,b⟩ := Metric.isOpen_iff.mp cl.isOpen_compl q hq
    exact ⟨ε,p,fun _ => b⟩
  obtain ⟨ε,ep,ball⟩ := rad
  obtain ⟨r,d,J,rp,lt,dp,up,cj,edge,slope⟩ := lower_tent ca dg touch below strict
    (lt_min ep pi_pos)
  obtain ⟨re,rπ⟩ := lt_min_iff.mp lt
  have localJ : ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
      ∀ z ∈ Metric.closedBall q r, J y - J x ≤ ‖A z (y-x)‖ :=
    fun x hx y hy z hz => (le_add_of_nonneg_right
      (mul_nonneg dp.le (norm_nonneg _))).trans (slope x hx y hy z hz)
  by_cases hq : q ∈ S
  · obtain ⟨U,dom,ux,ut,near⟩ := periodic_bump ca px pt h.1 h.2.1 h.2.2 rp rπ up cj edge localJ
    apply crit q hq U ⟨dom,ux,ut⟩ d dp
    refine ⟨_,inter_mem (Metric.closedBall_mem_nhds q rp) near,?_⟩
    rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
    change U x = J x at ex
    change U y = J y at ey
    rw [ex,ey]
    exact slope x hx y hy x hx
  have le := env.2.2 _ (h.1.bump rp edge localJ) (fun x hx => by
    have out : x ∉ Metric.closedBall q r := fun a =>
      ball hq (Metric.closedBall_subset_ball re a) hx
    rw [ite_eq_right out]
    exact env.2.1 x hx) q
  rw [ite_eq_left (Metric.mem_closedBall_self rp.le)] at le
  exact up.not_ge ((le_max_right _ _).trans le)

theorem anchor_envelope (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (p : ℝ × ℝ) (hp : CriticalAnchor A m p) (h : PeriodLift A m H) :
    ∃ F, PeriodLift A m F ∧ ViscosityEikonal A F ∧ F p = H p ∧ ∀ x, H x ≤ F x := by
  let D := {q : ℝ × ℝ | q-p ∈ angleGrid}
  have cl : IsClosed D := grid_closed.preimage (continuous_id.sub continuous_const)
  have crit : ∀ q ∈ D, CriticalAnchor A m q := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩ U hu d dp
    obtain ⟨k,hk⟩ := (cos_eq_one_iff (x-p.1)).mp hx
    obtain ⟨n,hn⟩ := (cos_eq_one_iff (t-p.2)).mp ht
    have e : (x,t) = (p.1+k • (2*π),p.2+n • (2*π)) := by
      rw [zsmul_eq_mul,zsmul_eq_mul,hk,hn]
      simp
    rw [e,hu.grid_slack px pt]
    exact hp U hu d dp
  obtain ⟨M,b⟩ := bounded_metric ca px pt
  obtain ⟨dom,hx,ht⟩ := h
  have dp : p ∈ D := by simp [D,angleGrid]
  obtain ⟨F,env⟩ := dom.greatest ⟨p,dp⟩ b
  have per : PeriodLift A m F := by
    refine ⟨env.1,?_,?_⟩
    · have eq := env.shift (2*π,0) 0 (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,px])
        (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,D,angleGrid,add_sub_right_comm x])
        (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,hx])
      exact fun x t => by simpa [Prod.mk_add_mk] using eq (x,t)
    · have eq := env.shift (0,2*π) m (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,pt])
        (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,D,angleGrid,add_sub_right_comm t])
        (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,ht])
      exact fun x t => by simpa [Prod.mk_add_mk] using eq (x,t)
  have le := env.2.2 H dom (fun _ _ => le_rfl)
  refine ⟨F,per,⟨(env.1.local_lipschitz ca).continuous,?_⟩,(env.2.1 p dp).antisymm (le p),le⟩
  intro q G dg touch
  exact ⟨dominated_upper ca env.1 dg touch,critical_lower ca px pt per cl crit env dg touch⟩

theorem critical_viscosity (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (best : IsGreatest {l | Allowed A l} m) :
    ∃ F, PeriodLift A m F ∧ ViscosityEikonal A F := by
  obtain ⟨p,hp⟩ := critical_anchor px pt best
  obtain ⟨H,h⟩ := best.1
  obtain ⟨F,per,sol,_,_⟩ := anchor_envelope ca px pt p hp h
  exact ⟨F,per,sol⟩

end PlasmaLean.Circular.Construction.Flow
