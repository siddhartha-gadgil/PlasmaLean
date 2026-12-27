/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLayerScaled
public import PlasmaLean.Design.CircularMovingGraphCoilThermal

/-! # Interior transport throughout a prescribed compact observation set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal






open PhaseData


def Protected (B : Space → Space) (S W : Set Space) :=
  ∃ U : Set Space, IsOpen U ∧ S ⊆ U ∧ closure U ⊆ W ∧
    ∀ {ι : Type} [Finite ι] (k β h : ι → ℝ) (δ : ℝ),
      (∀ i, 0 < h i) → (∀ i, 0 < β i) → 0 < δ → δ < 1/2 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
        ∃ F : Space → Space, EqOn F (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' U) ∧
          ContDiff ℝ 1 (cartField F) ∧ ∀ i, ∃ φ, ReversibleFlow (k i) (cartField F) φ ∧
            ThermalHistory φ ((fun x => L • x) '' U) ((fun x => L • x) '' S)
              (h i) (β i) δ (c*L^2) ∧
            ∀ R z, EmbeddedTorus R z → core R z ⊆ S →
              PrefixBalance φ (h i) (β i) δ (c*L^2) ((fun x => L • x) '' U)
                ((fun x => L • x) '' core R z)

theorem protected_compact {B : Space → Space} {W S : Set Space}
    (vac : VacuumField W B) (cp : IsCompact S) (sub : S ⊆ W) : Protected B S W := by
  obtain ⟨r,pr,safe⟩ := cp.exists_cthickening_subset_open vac.isOpen sub
  have win : ThermalWindow B (cthickening r S) := thermal_window (interior_window vac cp.cthickening safe)
  have su := self_subset_thickening pr S
  have uk := thickening_subset_cthickening r S
  refine ⟨thickening r S,isOpen_thickening,su,
    (closure_minimal uk isClosed_cthickening).trans safe,?_⟩
  intro ι inst k β h δ ph pb pd hd
  obtain ⟨c,pc,go⟩ := win (fun _ => thickening r S) (fun _ => S) k β h δ
    (fun _ => isOpen_thickening) (fun _ => uk) (fun _ => cp) (fun _ => su) ph pb pd hd
  refine ⟨c,pc,?_⟩
  filter_upwards [go] with L data
  obtain ⟨pl,F,eq,cg,all⟩ := data
  refine ⟨pl,F,eq.mono (image_mono uk),cg,?_⟩
  intro i
  obtain ⟨φ,f,hist⟩ := all i
  exact ⟨φ,f,hist,fun _ _ emb inc => hist.core_rates pl cp emb inc⟩

end Flights
namespace InteriorSeed
open PhaseData Stress

variable {p : Poly} {s o : InteriorSeed p} {B : Space → Space} {W : Set Space}

def ProtectedPair (s o : InteriorSeed p) (B : Space → Space) (W : Set Space) :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    closure (core R z) ⊆ core S w ∧ core R z ⊂ core S w ∧
    closure (core S w) ⊆ W ∧ Flights.Protected B (closure (core S w)) W

theorem PulsePair.protected_pair (h : s.PulsePair o B W) (vac : VacuumField W B) :
    s.ProtectedPair o B W := by
  obtain ⟨R,z,S,w,i,j,dis,_,_,nest,_,proper,cl,_,_,_,_,_,_,_,_,_,second,_⟩ := h
  exact ⟨R,z,S,w,i,j,dis,nest,proper,cl,Flights.protected_compact vac second.compact cl⟩

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
