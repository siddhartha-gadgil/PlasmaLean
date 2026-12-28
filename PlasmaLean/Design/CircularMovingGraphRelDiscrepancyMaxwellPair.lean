/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLightPair
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedBill

/-! # Local field and particle tests suffice for the coupled cone estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

variable {X' Y' J' : Spacetime → Space} {ρ' : Spacetime → ℝ}
    {A' B' U' V' : Space → Space} {F' : Fin 6 → XP → ℝ} {χ : Space → ℝ}

open Column Column.Sheet Column.Change.Wedge Rel.Kernel.Local.Reaction

variable {T C K : ℝ} {c : Coordinates} {α : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}

def FinalBound (t : ℝ) (D : Set Space) (c : Coordinates) (f : Cone.Box)
    (E B : Space → Space) :=
  ∀ᵐ x ∂volume.restrict D, lift c f (WithLp.toLp 2 (t,x)) ≤ ‖E x‖ + ‖B x‖

/-- Local realizations can differ on each ball.  Only the discrepancy, its cap,
the cone box, and constants in the source and force bounds have to be common. -/
def Pair (t L : ℝ) (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (c : Coordinates)
    (g : Fin 6 → Remove.Domain → ℝ) (f : Cone.Box) (K : ℝ) (n : ℕ) : Prop :=
  ∃ (D : Set Space) (χ : Space → ℝ) (init : Space → Cell)
    (F F' Q Q' : Slots ℝ) (M M' : Slots Space) (X X' Y Y' : Spacetime → Space)
    (A A' B B' U U' V V' : Space → Space),
    IsCompact D ∧ closedBall 0 (n+t) ⊆ D ∧ ContDiff ℝ ∞ χ ∧
    Solution t L D m q F X Y A B U V ∧ Solution t L D m q F' X' Y' A' B' U' V' ∧
    TensorLaw t L D m rate F Q M χ init ∧ TensorLaw t L D m rate F' Q' M' χ init ∧
    Agreement t L D χ (F-F') (X-X') (Y-Y') (A-A') (B-B') ∧
    Data t L D (restrictSlots χ (F-F')) (restrictSlots χ (Q-Q')) (restrictSlots χ (M-M'))
      c g f K ∧ FinalBound t (ball (0:Space) n) c f (trim χ (U-U')) (trim χ (V-V'))

theorem witness (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (pt : t ∈ Icc 0 T)
    (w : Packet.Discrepancy T L C g) (p : 0 ≤ K)
    (u : ∀ n, Pair t L m q rate c g f K n) (α : Fin 6 → ℝ) :
    Witness t L m q rate α c (Packet.ordinary w) f (Packet.activeSingular w α)
      (Rays.factor L K) := by
  intro n
  obtain ⟨D,χ,init,F,F',Q,Q',M,M',X,X',Y,Y',A,A',B,B',U,U',V,V',d,s,h,l,r,
    i,j,z,a,b⟩ := u n
  exact ⟨D,_,_,_,_,_,d,s,a.budget α d w pt.2 p,
    Solution.both d pt.1 pm h l r z s i j a.phase,b⟩

theorem witness_ae (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (w : Packet.Discrepancy T L C g) (p : 0 ≤ K)
    (u : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), Pair t L m q rate c g f K n) (α : Fin 6 → ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Witness t L m q rate α c (Packet.ordinary w) f (Packet.activeSingular w α)
        (Rays.factor L K) := by
  filter_upwards [ae_all_iff.mpr u,ae_restrict_mem measurableSet_Icc] with t h pt
  exact witness pm q pt w p h α

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
