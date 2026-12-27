/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGalerkin

/-! # Linear lift of arbitrary interface trial spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank


namespace Dilation
variable {L : ℝ}


variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (μ γ p q : ℝ)



variable (hc : ContinuousOn H K) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]



def heights : motions v H N M hc →ₗ[ℝ] Label × Label where
  toFun u := (u.val.1,u.val.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def FullTrace : Prop :=
  ∀ h k : Label, ContDiff ℝ 1 h → Periodic h → ContDiff ℝ 1 k → Periodic k →
    ∃ u : motions v H N M hc, u.val.1 = h ∧ u.val.2.1 = k

def Detected : Prop :=
  ∀ L : ℝ, 0 < L → ∀ u : motions v H N M hc, kineticMap v H N M hc L u = 0 →
    u.val.1 = 0 ∧ u.val.2.1 = 0

def Trial (T : X →ₗ[ℝ] Label × Label) : Prop :=
  Function.Injective T ∧ ∀ x : X, ContDiff ℝ 1 (T x).1 ∧ Periodic (T x).1 ∧
    ContDiff ℝ 1 (T x).2 ∧ Periodic (T x).2

theorem lift_trial (full : FullTrace v H N M hc) (det : Detected v H N M hc)
    (T : X →ₗ[ℝ] Label × Label) (tr : Trial T) :
    ∃ P : X →ₗ[ℝ] motions v H N M hc, (heights v H N M hc).comp P = T ∧
      ∀ L : ℝ, 0 < L → Function.Injective ((kineticMap v H N M hc L).comp P) := by
  have ex (x : X) : ∃ u : motions v H N M hc, heights v H N M hc u = T x := by
    obtain ⟨ch,ph,ck,pk⟩ := tr.2 x
    obtain ⟨u,e,f⟩ := full _ _ ch ph ck pk
    exact ⟨u,Prod.ext e f⟩
  choose u eq using ex
  let b := Module.finBasis ℝ X
  let P := b.constr ℝ (fun i => u (b i))
  have a : (heights v H N M hc).comp P = T := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,show P (b i) = u (b i) from b.constr_basis ℝ _ _,eq]
  refine ⟨P,a,fun L pl => (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  obtain ⟨e,f⟩ := det L pl (P x) hx
  apply tr.1
  rw [map_zero,← a]
  exact Prod.ext e f

def Galerkin : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    ∀ T : X →ₗ[ℝ] Label × Label, Trial T →
    ∃ P : X →ₗ[ℝ] motions v H N M hc, (heights v H N M hc).comp P = T ∧
      ∀ L : ℝ, 0 < L → Function.Injective ((kineticMap v H N M hc L).comp P) ∧
        ∀ γ : ℝ, Evolves v H N M μ γ p q hc L P

theorem galerkin (full : FullTrace v H N M hc) (det : Detected v H N M hc)
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y))) :
    Galerkin v H N M μ p q hc := by
  intro X _ _ _ T tr
  obtain ⟨P,eq,inj⟩ := lift_trial v H N M hc full det T tr
  exact ⟨P,eq,fun L pl => ⟨inj L pl,fun γ =>
    evolves v H N M μ γ p q hc pl P (inj L pl) ci co⟩⟩

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
