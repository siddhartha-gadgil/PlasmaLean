-- evolve: parents = gen-000/oblique
-- evolve: strategy = crossover with its reflected pair
def candidate : List FlowMode := [⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨1, -2, 1⟩, ⟨2, -1, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 400 := by rfl
