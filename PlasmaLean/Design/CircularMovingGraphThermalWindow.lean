/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSignedRate

/-! # Simultaneous temperature and signed inventory control -/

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





structure ThermalHistory (φ : ℝ → Phase → Phase) (U S : Set Space) (h β δ H : ℝ) : Prop where
  observed : ∀ T ∈ Icc 0 H, Observed φ U S h β δ T
  profiles : ∀ T ∈ Icc 0 H,
    ∃ (n : ℕ) (t : ℝ), t ∈ Ico 0 h ∧ n*h+t = T ∧
      ∀ x ∈ S, let p := fun v => deficit φ U h n t (Liouville.phase x v)
        thermalTemp β p ∈ Icc ((1-2*δ)*(1/(2*β))) ((1/(2*β))/(1-δ)) ∧
        ‖drift β (fun v => 1-p v)‖^2 ≤ (δ/(1-δ))^2 * (3 * (1/(2*β)))
  balance : ∀ (en : Bool) {D : Set Space} {A : ℝ}, D ⊆ S → MeasurableSet D →
    0 ≤ A → LinearLayer D A →
    ∃ g : ℝ → ℝ, (∀ (n : ℕ) t, t ∈ Icc 0 h →
        g (n*h+t) = (forwardMass φ U h n t β en D).toReal) ∧
      LipschitzOnWith (layerRate β en A) g (Ici 0) ∧
      g 0 = (ensemble (Liouville.weight β en)).real (loc ⁻¹' D) ∧
      ∀ T ∈ Icc 0 H, IntervalIntegrable (fun t => -deriv g t) volume 0 T ∧
        (∫ t in (0:ℝ)..T, -deriv g t) = g 0 - g T ∧
        (∫ t in (0:ℝ)..T, -deriv g t) ∈ Icc 0 (δ * g 0)

def ThermalWindow (B : Space → Space) (K : Set Space) :=
  ∀ {ι : Type} [Finite ι] (U S : ι → Set Space) (k β h : ι → ℝ) (δ : ℝ),
    (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ K) → (∀ i, IsCompact (S i)) →
    (∀ i, S i ⊆ U i) → (∀ i, 0 < h i) → (∀ i, 0 < β i) → 0 < δ → δ < 1/2 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∃ F : Space → Space, EqOn F (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) ∧
        ContDiff ℝ 1 (cartField F) ∧ ∀ i, ∃ φ, ReversibleFlow (k i) (cartField F) φ ∧
          ThermalHistory φ ((fun x => L • x) '' U i) ((fun x => L • x) '' S i)
            (h i) (β i) δ (c*L^2)

theorem thermal_window {B : Space → Space} {K : Set Space}
    (w : InteriorWindow B K) : ThermalWindow B K := by
  intro ι inst U S k β h δ op uk cs su ph pb pd hd
  obtain ⟨c,pc,go⟩ := w U S k β h δ op uk cs su ph pb pd
  refine ⟨c,pc,?_⟩
  filter_upwards [go] with L data
  obtain ⟨pl,F,eq,cg,all⟩ := data
  refine ⟨pl,F,eq,cg,?_⟩
  intro i
  obtain ⟨φ,f,obs⟩ := all i
  have o : IsOpen ((fun x => L • x) '' U i) :=
    (Homeomorph.smulOfNeZero L pl.ne').isOpenMap _ (op i)
  refine ⟨φ,f,obs,fun T ht => temperature_observed f o (pb i) pd hd (obs T ht),?_⟩
  intro en D A sub md pa shell
  have fd : volume D ≠ ⊤ := ne_top_of_le_ne_top
    ((cs i).image (show Continuous (fun x : Space => L • x) by fun_prop)).measure_lt_top.ne
    (measure_mono sub)
  obtain ⟨g,rep,lip,init,rate⟩ := signed_rate f cg o (ph i) (pb i) en md
    (sub.trans (image_mono (su i))) fd pa shell
  refine ⟨g,rep,lip,init,?_⟩
  intro T ht
  obtain ⟨int,net,bd⟩ := rate T ht.1
  exact ⟨int,net,bd sub (obs T ht)⟩

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
