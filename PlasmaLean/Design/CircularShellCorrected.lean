/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellTrialConstruction
public import PlasmaLean.Design.CircularShellProject

/-! # Vacuum continuation of the orthogonal projection at physical amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData
open scoped RealInnerProductSpace

def Corrected (K : Map3) (B W : Space → Space) (L t ε : ℝ) :=
  ∃ (δ : ℝ) (H : Space → Space), 0 < δ ∧ VacuumField (thickening δ (range K)) H ∧
    ZeroPeriod K H ∧ (∀ q, ∃ v, fderiv ℝ K q v = H (K q)) ∧
    (∀ q v, ⟪H (K q),fderiv ℝ K q v⟫ = ⟪L • W (K q),fderiv ℝ K q v⟫) ∧
    ∀ q, ‖H (K q) - L • W (K q)‖ < ε ∧
      |‖H (K q)‖^2 - (‖L • B (K q)‖^2 + t)| < ε

theorem corrected_collar {R z : ℝ → ℝ → ℝ} {B W : Space → Space} {U : Set Space} {L t ε : ℝ}
    (i : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (vw : VacuumField U W) (zero : ZeroPeriod (torusMap R z) (L • W)) (pe : 0 < ε)
    (err : Defect U B W L t (min (ε/2) 1) (torusMap R z)) :
    Corrected (torusMap R z) B W L t ε := by
  let K := torusMap R z
  obtain ⟨F,c,af,fx,fu,pot⟩ := shell_potential i ak err.1 (vw.smul L) (b := 0) (zero 0)
  have kx (x y) : K (x+2*π,y) = K (x,y) := by
    simpa [K,Prod.mk_add_mk] using i.periodicTorus.torusMap_add_θ (x,y)
  have ku (x y) : K (x,y+2*π) = K (x,y) := by
    simpa [K,Prod.mk_add_mk] using i.periodicTorus.torusMap_add_φ (x,y)
  obtain ⟨ax,xa,xu,tan,dual⟩ := project_regular ak af i.immersion kx ku
    (fun x y => by rw [fx,add_zero]) fu
  obtain ⟨δ,pd,H,vh,val⟩ := Cauchy.torus_collar i i.injective xa xu
    (fun q => Cauchy.immersed_extension (ak q trivial) (ax q trivial) (af q trivial)
      (Eventually.of_forall dual) (i.immersion q))
  have eq (q v) : ⟪H (K q),fderiv ℝ K q v⟫ = ⟪(L • W) (K q),fderiv ℝ K q v⟫ := by
    unfold K
    rw [val,dual,pot]
  refine ⟨δ,H,pd,vh,?_,fun q => by rw [val]; exact tan q,eq,?_⟩
  · intro u
    change (∫ s in (0:ℝ)..2*π, ⟪H (K (s,u)),fderiv ℝ K (s,u) (1,0)⟫) = 0
    simp_rw [eq]
    exact zero u
  intro q
  obtain ⟨jump,v,bv⟩ := err.2 q
  obtain ⟨best,sq⟩ := project_error i.immersion pot q
  rw [val]
  have small := (best v).trans_lt bv
  obtain ⟨h1,h2⟩ := lt_min_iff.mp small
  refine ⟨h1.trans (half_lt_self pe),?_⟩
  rw [sq,Pi.smul_apply,sub_right_comm]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_of_nonneg (sq_nonneg ‖surfaceGrad (torusMap R z) F q - L • W (torusMap R z q)‖)]
  have hj := (lt_min_iff.mp jump).1
  rw [Pi.smul_apply] at h1 h2
  nlinarith [norm_nonneg (surfaceGrad (torusMap R z) F q - L • W (torusMap R z q))]

end Persist

end PlasmaLean.Circular.Construction.Flow
