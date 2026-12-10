module

public import SpectralRegularisation.Implementation.RootBatchTriangleScalarFieldsWork
public import SpectralRegularisation.Implementation.RootBatchPrepareTrianglePlanesWork
public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Packed NLARealRegisterFrames

def triangleResidentSetup : List Assignment := [
  .literal 132615 0,.add 132701 133022 132615,.add 132810 133021 132615]
def publishTrianglePlanes : List Assignment := [
  .literal 132614 0,.add 132811 132870 132614,.add 132812 132871 132614,
  .add 132813 132872 132614,.add 132814 132873 132614]
def prepareResidentR := sequenceProgram (program triangleResidentSetup)
  (sequenceProgram installTriangleScalars
    (sequenceProgram prepareTrianglePlanes (program publishTrianglePlanes)))

/-- Materialize the actual decoded occupied R block. The existing packer
divides R by four; the later descriptor installer restores that factor. -/
theorem prepare_resident_r (a : MachineState) (pc : a.pc = 0) (n d m start base b : ℕ)
    (N : a.indices 133020 = n) (D : a.indices 133021 = d) (M : a.indices 133022 = m)
    (S : a.indices 133024 = start) (A : a.indices 133023 = base)
    (rawBits : a.indices 132702 = b) (rows : d ≤ n) (width : start+m ≤ n)
    (live : base+2*(n*n) ≤ a.indices 31) (n2 : 2 ≤ n) (budget : (2*n)^4 ≤ 2^b)
    (R : ℕ → ℕ → ℂ)
    (input : ∀ i<d, ∀ j<m, NLAPolynomialDegree.readComplex a.memory base (i*n+start+j) = R i (start+j))
    (bound : ∀ i<d, ∀ j<m, ‖R i (start+j)‖ ≤ 4) :
    ∃ t f, execute prepareResidentR t a = some f ∧ Halted prepareResidentR f ∧
      t ≤ d*(12*m+16)+18*(d*m)+2*(d*m*(7*(26*b)+26)+4*d+m*(15*d+12)+34)+9*b+3*d+119 ∧
      ResidentR f n b d m (fun p i j => complexPlane p (R i (start+j)/4)) ∧
      (∀ x, x<a.indices 31 → f.memory x = a.memory x) ∧
      (∀ k, 178214 ≤ k → f.indices k = a.indices k) ∧
      (∀ k, 178207 ≤ k → f.registers k = a.registers k) := by
  obtain ⟨setup,setupHalt,_⟩ := program_correct triangleResidentSetup a pc
  let c := {run triangleResidentSetup a with pc := 0}
  have setupIndex (k : ℕ) (large : 132810 < k) : c.indices k = a.indices k := by
    change (run triangleResidentSetup a).indices k = a.indices k
    apply run_index_outside triangleResidentSetup a k
    intro q member eq
    have small : destination q ≤ 132810 := by
      have all : ∀ q ∈ triangleResidentSetup, destination q ≤ 132810 := by decide +kernel
      exact all q member
    omega
  have cb : c.indices 132702 = b := by
    simp [c,run,triangleResidentSetup,applyAssignment,destination,value,rawBits]
  have cd : c.indices 132810 = d := by
    simp [c,run,triangleResidentSetup,applyAssignment,destination,value,D]
  have cm : c.indices 132701 = m := by
    simp [c,run,triangleResidentSetup,applyAssignment,destination,value,M]
  obtain ⟨g,scalar,hg,gb,mesh,shift,radix,place,mem,ix,regs,_,_⟩ :=
    install_triangle_scalars c rfl b d cb cd
  let g0 := {g with pc := 0}
  have arg (k : ℕ) (high : 132810 < k) (low : k < 178210) : g0.indices k = a.indices k := by
    apply (ix k low ?_).trans (setupIndex k high)
    simp [triangleScalarSetup,destination]
    omega
  have count : g0.indices 132701 = m := (ix _ (by decide) (by simp [triangleScalarSetup,destination])).trans cm
  have height : g0.indices 132810 = d := (ix _ (by decide) (by simp [triangleScalarSetup,destination])).trans cd
  have memory : g0.memory = a.memory := mem.trans (run_memory _ _)
  have top : g0.indices 31 = a.indices 31 := by
    apply (ix _ (by decide) (by simp [triangleScalarSetup,destination])).trans
    simp [c,run,triangleResidentSetup,applyAssignment,destination,value]
  obtain ⟨u,h,pack,hh,clock,planes,ranges,old⟩ := prepare_triangle_planes g0 rfl n d m start base b
    ((arg _ (by decide) (by decide)).trans N) ((arg _ (by decide) (by decide)).trans D)
    ((arg _ (by decide) (by decide)).trans M) ((arg _ (by decide) (by decide)).trans S)
    ((arg _ (by decide) (by decide)).trans A) rows width (top ▸ live) (by omega) budget
    gb mesh shift radix R (by simpa only [memory] using input) bound
  have keptIndex (k : ℕ) (ok : programKeepsIndex prepareTrianglePlanes k) : h.indices k = g.indices k :=
    by
      change h.indices k = g0.indices k
      exact execute_keeps_index _ _ _ _ _ ok pack
  have keptReals : ∀ k, 132730 ≤ k → h.registers k = g.registers k := by
    apply execute_keeps_large_reals _ _ _ _ _ _ pack
    unfold programRealWritesBelow
    decide +kernel
  let h0 := {h with pc := 0}
  obtain ⟨publish,publishHalt,_⟩ := program_correct publishTrianglePlanes h0 rfl
  let f := run publishTrianglePlanes h0
  have fmem : f.memory = h.memory := run_memory _ _
  have fi (k : ℕ) (outside : k ∉ publishTrianglePlanes.map destination) : f.indices k = h.indices k := by
    apply run_index_outside
    intro q member eq
    exact outside (List.mem_map.mpr ⟨q,member,eq.symm⟩)
  have fr : f.registers = h.registers := run_reals _ _
  have columns (p : Bool) : f.indices (nextColumn p) = h.indices (planeColumn p) := by
    cases p <;> simp [f,h0,run,publishTrianglePlanes,applyAssignment,destination,value,nextColumn,planeColumn]
  have biases (p : Bool) : f.indices (nextBias p) = h.indices (planeBias p) := by
    cases p <;> simp [f,h0,run,publishTrianglePlanes,applyAssignment,destination,value,nextBias,planeBias]
  have frontier : f.indices 31 = h.indices 31 := fi _ (by simp [publishTrianglePlanes,destination])
  have resident : ResidentR f n b d m (fun p i j => complexPlane p (R i (start+j)/4)) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,n2,by omega,budget,?_,?_,?_,?_⟩
    · exact (fi _ (by simp [publishTrianglePlanes,destination])).trans
        ((keptIndex _ (by unfold programKeepsIndex; decide +kernel)).trans count)
    · exact (fi _ (by simp [publishTrianglePlanes,destination])).trans
        ((keptIndex _ (by unfold programKeepsIndex; decide +kernel)).trans height)
    · exact (fi _ (by simp [publishTrianglePlanes,destination])).trans
        ((keptIndex _ (by unfold programKeepsIndex; decide +kernel)).trans gb)
    · exact (congrFun fr _).trans ((keptReals _ (by decide)).trans mesh)
    · exact (congrFun fr _).trans ((keptReals _ (by decide)).trans shift)
    · exact (congrFun fr _).trans ((keptReals _ (by decide)).trans radix)
    · exact (congrFun fr _).trans ((keptReals _ (by decide)).trans place)
    · intro p i hi j hj
      apply bounded_plane
      rw [norm_div]
      norm_num
      linarith [bound i hi j hj]
    · intro p; rw [columns,frontier]; exact (ranges p).1
    · intro p; rw [biases,frontier]; exact (ranges p).2
    · intro p; rw [columns,biases,fmem]; exact planes p
  have tailRun := execute_sequence _ _ _ _ _ _ _ pack hh publish
  have middleRun := execute_sequence _ _ _ _ _ _ _ scalar hg tailRun
  have totalRun := execute_sequence _ _ _ _ _ _ _ setup setupHalt middleRun
  refine ⟨_,_,totalRun,halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ publishHalt)),?_,⟨resident.count,resident.height,resident.bits,resident.mesh,resident.limit,resident.radix,resident.place,resident.positive,resident.small,resident.budget,resident.bounds,resident.cs,resident.bs,resident.data⟩,?_,?_,?_⟩
  · change 3+1+(9*b+3*d+48+1+(u+1+5)) ≤ _
    omega
  · intro x hx
    exact (congrFun fmem x).trans ((old x (by rw [top]; exact hx)).trans (congrFun memory x))
  · intro k high
    exact execute_keeps_large_indices prepareResidentR 178214 _ a _
      (by unfold programIndexWritesBelow; decide +kernel) totalRun k high
  · intro k high
    exact execute_keeps_large_reals prepareResidentR 178207 _ a _
      (by unfold programRealWritesBelow; decide +kernel) totalRun k high

end NLARootBatch.TriangularPreparation
end



