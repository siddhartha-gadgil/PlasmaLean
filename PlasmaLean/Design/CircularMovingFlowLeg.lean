/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowShort

/-! # Complex flow charts centered on bounded real trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy




open Travel


def ControlledLeg (V : Space → Space) (C : ℝ) (y : ℝ → Plane) (a b : ℝ) :=
  ∀ t ∈ uIcc a b, HasDerivAt y (speedOf V t (y t)) t ∧
    ‖((1:ℝ),speedOf V t (y t))‖ ≤ C

def legArg (y : ℝ → Plane) (a b : ℝ) : Point × ℂ := (emb (a,y a),↑(b-a))

def FlowLeg (V : Space → Space) (C : ℝ) (y : ℝ → Plane) (a b ρ B : ℝ) :=
  ∃ G : Point × ℂ → Point, AnalyticOnNhd ℂ G (ball (legArg y a b) ρ) ∧
    (∀ z ∈ ball (legArg y a b) ρ, ‖G z - emb (b,y b)‖ ≤ B) ∧
    ∀ {w : ℝ → Plane} {u v : ℝ}, ControlledLeg V C w u v →
      legArg w u v ∈ ball (legArg y a b) ρ → G (legArg w u v) = emb (v,w v)

variable {V : Space → Space} {C r M a b : ℝ} {y : ℝ → Plane}

theorem ControlledLeg.bound (h : ControlledLeg V C y a b) (pc : 0 < C)
    {t : ℝ} (ht : t ∈ uIcc a b) : dist (t,y t) (a,y a) ≤ C*|b-a| := by
  have der (z) (hz : z ∈ uIcc a b) : HasDerivAt (fun s => (s,y s)) (1,speedOf V z (y z)) z :=
    (hasDerivAt_id' z).prodMk (h z hz).1
  have hv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (der z hz).differentiableAt)
    (fun z hz => by rw [(der z hz).deriv]; exact (h z hz).2)
    (convex_uIcc a b) left_mem_uIcc ht
  have le := Real.dist_le_of_mem_uIcc ht (left_mem_uIcc (a := a) (b := b))
  rw [dist_comm a b,Real.dist_eq,dist_eq_norm] at le
  rw [dist_eq_norm]
  exact hv.trans (mul_le_mul_of_nonneg_left le pc.le)

def legSize (r C : ℝ) := min (r/4) (r/(4*C))

theorem short_leg (pc : 0 < C) (pr : 0 < r)
    (k : ShortFlow V (a,y a) r M) (h : ControlledLeg V C y a b) (le : |b-a| < legSize r C) :
    FlowLeg V C y a b (legSize r C) (2*M) := by
  obtain ⟨G,an,bd,eq⟩ := k
  let z := legArg y a b
  have sz : legSize r C ≤ r/4 := min_le_left _ _
  have sc : legSize r C * C ≤ r/4 := (le_div_iff₀ pc).mp
    ((min_le_right _ _).trans_eq (by ring : r/(4*C) = r/4/C))
  have base : dist z (emb (a,y a), (0 : ℂ)) = |b-a| := by
    simp [z,legArg,Prod.dist_eq,-Complex.ofReal_sub]
  have sub : ball z (legSize r C) ⊆ ball (emb (a,y a), (0 : ℂ)) r := by
    intro p hp
    rw [mem_ball] at hp ⊢
    linarith [dist_triangle p z (emb (a,y a), (0 : ℂ))]
  have center : z ∈ ball (emb (a,y a), (0 : ℂ)) r := by rw [mem_ball,base]; linarith
  have matchG {w : ℝ → Plane} {u v : ℝ} (d : ControlledLeg V C w u v)
      (near : legArg w u v ∈ ball z (legSize r C)) : G (legArg w u v) = emb (v,w v) := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at near
    have ini : dist (u,w u) (a,y a) < legSize r C := by
      simpa only [legArg,z,emb_dist] using near.1
    have len : |v-u-(b-a)| < legSize r C := by
      simpa only [legArg,z,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using near.2
    have len' : |v-u| < 2*legSize r C := by linarith [abs_sub_abs_le_abs_sub (v-u) (b-a)]
    refine eq (by linarith : |v-u| < r) (y := w) ?_ (fun t ht => (d t ht).1)
    intro t ht
    rw [mem_ball]
    linarith [dist_triangle (t,w t) (u,w u) (a,y a),d.bound pc ht,mul_lt_mul_of_pos_left len' pc]
  have ctr : G z = emb (b,y b) := matchG h (mem_ball_self ((abs_nonneg _).trans_lt le))
  refine ⟨G,fun _ hz => an _ (sub hz),?_,fun {_ _ _} hw m => matchG hw m⟩
  intro p hp
  rw [← ctr]
  exact (norm_sub_le_norm_sub_add_norm_sub (G p) (emb (a,y a)) (G z)).trans
    (by rw [norm_sub_rev _ (G z)]; linarith [bd p (sub hp),bd z center])

end Persist
end PlasmaLean.Circular.Construction.Flow
