/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingSolution
public import PlasmaLean.Design.CircularMovingGraphAuditWindingUniform

/-! # Identifying the real graph with the complex potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}
  {s L E x d m M r : ℝ} {t : ℝ} {J : Lift} {A : Angular}

structure Realized (g : MetricData) (t x r : ℝ) (l : Labels) (A : Angular)
    (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x l.b.re) : Prop where
  safe : ∀ z, (z,G.mom z) ∈ g.safe t r
  winding : g.Winding t x r l.b.re G
  smooth : AnalyticOnNhd ℝ G.F univ
  label : AnalyticOnNhd ℝ G.A univ
  inverse : G.A = slice A
  potential : G.F = slice (WindingAudit.potential l A)

theorem restrict {w : Allowed q x} {f : ComplexMetric} {Z : ℕ → Lift}
    (h : u.Sequence w Z) (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ)
    (sol : Solution f t x (q.s/2) (limit Z t) A)
    (reg : g.Regular) (pr : 0 < r) (seed : slice (u.seed t).X = Prod.fst)
    {U : Domain (g.H t) (g.V t) m M} (eq : U.S = g.safe t r) (comp : u.Compatible t U) :
    ∃ G, Realized g t x r (limit Z t) A G := by
  have b := (periods h ht).1
  obtain ⟨y,v⟩ := labels h ht
  obtain ⟨G,i,c,a',_,ax,w⟩ := h.specified_graph seed ht comp
    (β := (limit Z t).b.re) (Complex.continuous_re.continuousAt.tendsto.comp b)
    (X := (limit Z t).X) (W := (limit Z t).W)
    (fun _ h => (y _ h).2.1) (fun _ h => (v _ h).2.1)
  rw [eq] at i
  have re := (sol.real rfl).2.1
  have e (z) : ((slice A z):ℂ) = A (embedPoint z) :=
    Complex.ext rfl (re z.1 z.2).symm
  have k : G.A = slice A := by
    funext z
    have m : embedPoint z ∈ strip (q.s/2/2) := by
      simp [embedPoint,strip,half_pos (positive q)]
    have b : slice (limit Z t).X (slice A z,z.2) = z.1 := by
      change ((limit Z t).X ((slice A z:ℂ),z.2)).re = _
      rw [e]
      exact congrArg Complex.re (sol.label _ m).1
    simpa only [b,Prod.mk.eta] using ax (slice A z,z.2)
  refine ⟨G,i,MetricData.winding reg.pos pr G i,c,a',k,?_⟩
  funext z
  rw [w,k]
  change ((limit Z t).W ((slice A z:ℂ),z.2)).re = _
  rw [e]
  rfl

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
