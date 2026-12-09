-- evolve: parents = gen-001/paired_twentyfive, gen-001/shell25_axis
-- evolve: strategy = union and insert rotated axis
def candidate : List FlowMode := [⟨3, 4, 1⟩, ⟨4, 3, 1⟩, ⟨3, -4, 1⟩, ⟨4, -3, 1⟩, ⟨0, 5, 1⟩, ⟨5, 0, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 600 := by rfl
