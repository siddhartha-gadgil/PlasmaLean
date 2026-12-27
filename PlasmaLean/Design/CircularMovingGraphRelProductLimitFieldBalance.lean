/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldReplace

/-! # Weak evolution in a single physical field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample

open FieldData

namespace LocalDynamics

variable {A S L r t : ℝ} {m q : Fin 6 → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {Y : Space → MaxwellGroup.Fiber} {b : Space}
    {V V' : MaxwellGroup.State} {J J' : ℝ → MaxwellGroup.State}
    {s : Sensors} {B : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {H : Space → Space} {φ : Weight} {G : Species.Phase → ℝ}

variable {U : ℝ → Space → MaxwellGroup.Fiber}

/-- The physical field agrees at every time with every response to the
given data on an observation ball. -/
def Realizes (m q : Fin 6 → ℝ) (S L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (Y : Space → MaxwellGroup.Fiber) (U : ℝ → Space → MaxwellGroup.Fiber) : Prop :=
  ∀ A ∈ Ioo 0 S, ∀ b r V J, FieldData m q A L g Y b r V J →
    ∀ t ∈ Icc 0 A, ∀ᵐ x, x ∈ ball b r → forced V (fun s => -J s) t x = U t x

theorem forced_realizes (V : MaxwellGroup.State)
    (j : IntegrableOn J (Ioc 0 S))
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t) :
    Realizes m q S L g (⇑V) (fun t => ⇑(forced V (fun s => -J s) t)) :=
  fun _ a _ _ _ _ d _ ht => d.fixed a j e ht

variable (h : LocalDynamics s B P m q rate S L g G Y H)
    (u : Realizes m q S L g Y U)

include h u

/-- No radius is needed in the weak equation for a single field. -/
theorem balance_field (a : A ∈ Ioo 0 S) (v : Test φ)
    (d : ∀ i, ContDiff ℝ 2 (φ i)) (o : ∀ i y, φ i (A,y) = 0) :
    0 = terminalField s B P m q rate A L g G U H φ := by
  obtain ⟨r,p,l⟩ := Transport.windowed v.supp 0
  obtain ⟨V,J,f,t⟩ := h.balance A a 0 r p
  exact (t φ ⟨v,d,l⟩ o).trans (terminal_eq a.1.le l (u A a _ _ _ _ f))

/-- A.e. time slices use the same field as the distributional balance. -/
theorem trace_field :
    ∀ᵐ A ∂volume.restrict (Ioc 0 S), ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      phaseMoment L g φ A = terminalField s B P m q rate A L g G U H φ := by
  have l : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [h.trace,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae l]
    with A t v w φ k d
  have a : A ∈ Ioo 0 S := ⟨v.1,lt_of_le_of_ne v.2 w⟩
  obtain ⟨r,p,l⟩ := Transport.windowed k.supp 0
  obtain ⟨V,J,f,b⟩ := t 0 r p
  exact (b φ ⟨k,d,l⟩).trans (terminal_eq a.1.le l (u A a _ _ _ _ f))

omit h u

variable (w : LocalDynamics s B P m q rate S L g G (⇑V) H)
    (j : IntegrableOn J (Ioc 0 S))
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t)

include w j e

/-- One initial L² field and one common current drive every test. -/
theorem global_balance (a : A ∈ Ioo 0 S) (v : Test φ)
    (d : ∀ i, ContDiff ℝ 2 (φ i)) (o : ∀ i y, φ i (A,y) = 0) :
    0 = terminalField s B P m q rate A L g G
      (fun t => ⇑(forced V (fun s => -J s) t)) H φ :=
  w.balance_field (forced_realizes V j e) a v d o

theorem global_trace :
    ∀ᵐ A ∂volume.restrict (Ioc 0 S), ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      phaseMoment L g φ A = terminalField s B P m q rate A L g G
        (fun t => ⇑(forced V (fun s => -J s) t)) H φ :=
  w.trace_field (forced_realizes V j e)

end LocalDynamics

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
