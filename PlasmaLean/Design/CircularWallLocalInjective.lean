/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalExtension

/-! # Injectivity near the central invariant curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



open Persist Metric Filter Topology

private theorem uniform_center {E : Type} [NormedAddCommGroup E] (G : ℝ → E → Prop)
    (per : ∀ t x, G (t+2*π) x ↔ G t x)
    (loc : ∀ t, ∀ᶠ y : ℝ × E in 𝓝 (t,0), G y.1 y.2) :
    ∃ d : ℝ, 0 < d ∧ ∀ t x, ‖x‖ < d → G t x := by
  obtain ⟨d,_,pd,h⟩ := periodic_bound (fun t d _ => ∀ x, ‖x‖ < d → G t x)
    (fun _ _ t => by simp only [per])
    (fun _ _ _ _ _ h _ le _ x hx => h x (hx.trans_le le)) (by
      intro t
      obtain ⟨d,pd,sub⟩ := Metric.mem_nhds_iff.mp (loc t)
      refine ⟨d,0,pd,?_⟩
      filter_upwards [ball_mem_nhds t pd] with u hu
      intro x hx
      exact sub (show (u,x) ∈ ball (t,0) d by
        rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
        exact ⟨hu,hx⟩))
  exact ⟨d,pd,h⟩

theorem local_injective {F : Plane → Plane} {α r : ℝ} (pr : 0 < r)
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r)) (df : degree F)
    (eq : ∀ t, F (t,0) = (t+2*π*α,0))
    (det : ∀ x ∈ band (fun _ => 0) r, (fderiv ℝ F x).det = 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ InjOn F (band (fun _ => 0) s) := by
  have ins (t : ℝ) : (t,0) ∈ band (fun _ => 0) r := by simpa [band] using pr
  let G := fun (t : ℝ) (p : Plane × Plane) =>
    F ((t,0)+p.1) = F ((t,0)+p.2) → p.1 = p.2
  have per (t : ℝ) (x : Plane) :
      F ((t+2*π,0)+x) = F ((t,0)+x) + ((2*π,0):Plane) := by
    rw [← df]
    congr 1
    ext <;> simp
    ring
  obtain ⟨d,pd,inj⟩ := uniform_center G (fun t x => by simp [G,per]) (by
    intro t
    obtain ⟨D,_,inv,_⟩ := inverse_chart (af _ (ins t)) (by rw [det _ (ins t)]; exact one_ne_zero)
    have m (p : ℝ × Plane × Plane → Plane) (c : Continuous p) (z : p (t,0) = 0) :
        ∀ᶠ y in 𝓝 (t,0), D (F ((y.1,0)+p y)) = (y.1,0)+p y := by
      have l : Tendsto (fun y => (y.1,0)+p y) (𝓝 (t,0)) (𝓝 ((t,0):Plane)) := by
        simpa only [Pi.add_apply,z,add_zero] using!
          ((continuous_fst.prodMk (continuous_const (y := (0:ℝ)))).add c).tendsto (t,0)
      exact l.eventually inv
    filter_upwards [m _ continuous_snd.fst rfl,m _ continuous_snd.snd rfl] with y hy hz
    exact fun e => add_left_cancel (hy.symm.trans ((congrArg D e).trans hz)))
  obtain ⟨δ,pδ,near⟩ := uniform_center
    (fun t y => |(F (t,y)).1 - (t+2*π*α)| < d/2) (by
      intro t y
      have e : F (t+2*π,y) = F (t,y) + ((2*π,0):Plane) := by simpa using df (t,y)
      rw [e,add_right_comm t (2*π)]
      simp) (by
      intro t
      have c : ContinuousAt (fun y => |(F y).1 - (y.1+2*π*α)|) (t,0) :=
        ((af _ (ins t)).continuousAt.fst.sub (continuousAt_fst.add_const _)).abs
      exact c.eventually (gt_mem_nhds (by simpa [eq] using half_pos pd)))
  let s := min r (min d δ)
  refine ⟨s,lt_min pr (lt_min pd pδ),min_le_left _ _,?_⟩
  intro x hx y hy he
  have bound (x : Plane) (hx : x ∈ band (fun _ => 0) s) :
      |x.2| < d ∧ |(F x).1 - (x.1+2*π*α)| < d/2 := by
    have u : |x.2| < s := by simpa [band] using hx
    obtain ⟨l,v⟩ := lt_min_iff.mp (lt_min_iff.mp u).2
    exact ⟨l,near x.1 x.2 (by simpa using v)⟩
  obtain ⟨lx,bx⟩ := bound x hx
  obtain ⟨ly,by'⟩ := bound y hy
  rw [he] at bx
  have b : |y.1-x.1| < d := by
    rw [abs_lt] at bx by' ⊢
    constructor <;> linarith
  have e := inj x.1 (x-(x.1,0),y-(x.1,0)) (by
    simp [Prod.norm_def,max_lt_iff,lx,ly,b])
  simp [G,he] at e
  exact e

end PlasmaLean.Circular.Construction.Flow.RotationSeries
