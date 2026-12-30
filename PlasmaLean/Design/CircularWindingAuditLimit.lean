/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWindingMetric

/-! # The Newton labels and both angle derivatives on the complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

/-- Pointwise limits of both labels and of both periods, before
restricting the complex pressure drop to the real line. -/
def limit (G : ℕ → Lift) : Lift := fun t => {
  X := fun z => limUnder atTop (fun n => (G n t).X z)
  W := fun z => limUnder atTop (fun n => (G n t).W z)
  b := limUnder atTop (fun n => (G n t).b)
  c := limUnder atTop (fun n => (G n t).c) }

def ConvergesOn (s : ℝ) (f : ℕ → Angular) (g : Angular) :=
  ∀ z ∈ strip s, DifferentiableAt ℂ g z ∧
    Tendsto (fun n => f n z) atTop (𝓝 (g z)) ∧
    Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 (fderiv ℂ g z))

theorem converges {s : ℝ} {f : ℕ → Angular} (a : ComplexSteps s f) :
    ConvergesOn s f (fun z => limUnder atTop (fun n => f n z)) := by
  obtain ⟨v,p,l,d,e⟩ := a
  obtain ⟨g,_,b⟩ := strip_limit p l d e
  obtain ⟨D,k,_⟩ := uniform_steps (f := fun n => fderiv ℂ (f n)) p e
  have y (z : Angles) (hz : z ∈ strip s) :
      Tendsto (fun n => f n z) atTop (𝓝 (limUnder atTop (fun n => f n z))) := by
    rw [(b z hz).limUnder_eq]
    exact b z hz
  intro z hz
  have j := hasFDerivAt_of_tendstoUniformlyOn (strip_open s) k
    (fun n w hw => (l n w hw).hasFDerivAt) y hz
  exact ⟨j.differentiableAt,y _ hz,j.fderiv.symm ▸ k.tendsto_at hz⟩

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

theorem positive (q : Plan) : 0 < q.s/2 := by
  linarith [q.run.init,q.run.pos 0,q.run.room 0]

variable (h : u.Sequence w G)
include h

theorem labels (ht : t ∈ ball (0:ℂ) q.ρ) :
    ConvergesOn (q.s/2) (fun n => (G n t).X) (limit G t).X ∧
    ConvergesOn (q.s/2) (fun n => (G n t).W) (limit G t).W :=
  ⟨converges (h.steps ht).1,converges (h.steps ht).2⟩

theorem state (ht : t ∈ ball (0:ℂ) q.ρ) (hz : z ∈ strip (q.s/2)) :
    Tendsto (fun n => (G n t).state z) atTop (𝓝 ((limit G t).state z)) := by
  obtain ⟨_,x,j⟩ := (labels h ht).1 z hz
  obtain ⟨_,v,r⟩ := (labels h ht).2 z hz
  have e (k : Angles) : Continuous (fun f : Angles →L[ℂ] ℂ => f k) := by fun_prop
  exact x.prodMk_nhds (((e _).continuousAt.tendsto.comp j).prodMk_nhds
    (((e _).continuousAt.tendsto.comp j).prodMk_nhds
      (((e _).continuousAt.tendsto.comp r).prodMk_nhds ((e _).continuousAt.tendsto.comp r))))

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
