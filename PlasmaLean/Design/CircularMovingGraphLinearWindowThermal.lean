/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLinearWindow
public import PlasmaLean.Design.CircularMovingGraphProtectedCore

/-! # Simultaneous collisionless exit and thermal histories at the same scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist



namespace Persist.Flights
open Liouville

theorem ThermalHistory.shorten {φ : ℝ → Liouville.Phase → Liouville.Phase} {U S : Set Space} {h β δ H t : ℝ}
    (r : ThermalHistory φ U S h β δ H) (le : t ≤ H) : ThermalHistory φ U S h β δ t := by
  have inc : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right le
  refine ⟨fun x hx => r.observed x (inc hx),fun x hx => r.profiles x (inc hx),?_⟩
  intro en D A sub md pa la
  obtain ⟨g,rep,lip,init,rate⟩ := r.balance en sub md pa la
  exact ⟨g,rep,lip,init,fun x hx => rate x (inc hx)⟩

end Persist.Flights

namespace Persist.InteriorSeed

open CoilControl SmoothBoundary
open scoped Classical

variable {p : Poly} (s : InteriorSeed p)

open Liouville PlasmaLean.Design.ShapedWallSheet


open Flights

def LinearThermalPair (o : InteriorSeed p) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    ∃ W : Set Space, IsOpen W ∧ closure (core S w) ⊆ W ∧ closure W ⊆ U ∧
    ∀ τ : ℝ, 0 < τ → ∀ {ι : Type} [Finite ι] (a β δ h : ι → ℝ) (d : ℝ),
      (∀ i, a i ≠ 0) → (∀ i, 0 < β i) → (∀ i, 0 < δ i) →
      (∀ i, 0 < h i) → 0 < d → d < 1/2 →
      ∀ᶠ L : ℝ in atTop, 0 < L ∧
        let BL := fun x => B (L⁻¹ • x)
        let D := fun x : Space => L • x
        (∀ μ φ ψ : ℝ, 0 < μ →
          EmbeddedCurrentFreeTransform μ BL
            {⟨L • R,L • z,s.ι,φ⟩,⟨L • S,L • w,o.ι,ψ⟩} 0 (1/3)) ∧
        closure (D '' core R z) ⊆ D '' core S w ∧
        range (torusMap (L • R) (L • z)) ⊆ D '' core S w ∧
        D '' core R z ⊂ D '' core S w ∧ closure (D '' core S w) ⊆ D '' U ∧
        (∀ i, ExitBelow BL (D '' core R z) (a i) (β i) 1 (L*τ) (δ i) ∧
          ExitBelow BL (D '' shell R z S w) (a i) (β i) 1 (L*τ) (δ i)) ∧
        ∃ F : Space → Space, EqOn F BL (D '' W) ∧
          ContDiff ℝ 1 (cartField F) ∧ ∀ i, ∃ φ, ReversibleFlow (a i) (cartField F) φ ∧
            ThermalHistory φ (D '' W) (D '' closure (core S w)) (h i) (β i) d (L*τ) ∧
            ∀ T y, EmbeddedTorus T y → core T y ⊆ closure (core S w) →
              PrefixBalance φ (h i) (β i) d (L*τ) (D '' W) (D '' core T y)

/-- The same pair of embedded tori and the same spatial dilation support both
transport estimates. The killed thermal histories use an enclosing open set. -/
theorem LinearPair.thermal {s o : InteriorSeed p} {B : Space → Space} {U : Set Space}
    (pair : s.LinearPair o B U) (vac : VacuumField U B) (cp : IsCompact (closure U)) :
    s.LinearThermalPair o B U := by
  obtain ⟨R,z,S,w,i,j,dis,nest,inner,proper,cl,go⟩ := pair
  have cs : IsCompact (closure (core S w)) :=
    cp.of_isClosed_subset isClosed_closure (cl.trans subset_closure)
  obtain ⟨W,op,sw,wu,th⟩ := protected_compact vac cs cl
  refine ⟨R,z,S,w,i,j,dis,nest,inner,proper,cl,W,op,sw,wu,?_⟩
  intro τ pt ι inst a β δ h d ha hb pd ph hd small
  obtain ⟨c,pc,win⟩ := th a β h d ph hb hd small
  filter_upwards [go τ pt a β δ ha hb pd,win,eventually_ge_atTop (τ/c)] with L hl hist le
  obtain ⟨pl,tr,inc,sub,prop,cl',bound⟩ := hl
  obtain ⟨_,F,eq,cg,all⟩ := hist
  have time : L*τ ≤ c*L^2 := by
    rw [pow_two,← mul_assoc,mul_comm c L,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ pc).mp le |>.trans_eq (mul_comm L c)) pl.le
  refine ⟨pl,tr,inc,sub,prop,cl',bound,F,eq,cg,?_⟩
  intro r
  obtain ⟨φ,f,history,_⟩ := all r
  have a := history.shorten time
  exact ⟨φ,f,a,fun _ _ emb m => a.core_rates pl cs emb m⟩

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
