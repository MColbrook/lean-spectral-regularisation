module

/- Attributed higher-client port of ReferenceCauchyPencilValuesDataWork; original guarded
source SHA256 112e15a295bf4e16aa419763b8a43f364db19dea64bf7cb0fea4bd544e5566c8. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesCallsWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilValuesData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilKTableAlgebra
open NLAFFTClientReferenceCauchyPencilValuesProgram NLAFFTClientReferenceCauchyPencilValuesCalls

def outputBase (radix n k B : ℕ) : ℕ:=tableEnd radix n k B+2*samples n
def arenaBase (radix n k B : ℕ) : ℕ:=outputBase radix n k B+2*samples n
def finalEnd (radix n k B : ℕ) : ℕ:=arenaBase radix n k B+2*k*k

def pencilValue (n k lambda K L R j : ℕ) (memory : ℕ→ℝ) : ℂ :=
  Matrix.det (fun row col : Fin k => (if row.val=col.val then (1:ℂ) else 0)-
    ksValue n k lambda K L R row.val col.val j memory)*
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex memory lambda)).eval
        (NLAScalarCauchyExternalNodes.point (samples n) j)

structure Cached (N k O : ℕ) (s : MachineState) : Prop where
  count : s.indices 48706=N
  size : s.indices 48707=k
  output : s.indices 48704=O
  outEnd : s.indices 48711=O+2*N
  peak : s.indices 48710=O+2*N+2*k*k
  zero : s.indices 48790=0

theorem sweep_arguments (radix N k T O : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hk : s.indices 1=k) (hT : s.indices 15=T)
    (hO : s.indices 17=O) :
    let t:=prepared radix 1 2 sweepAssignments s
    Cached N k O t ∧ t.indices 43400=N ∧ t.indices 43401=k ∧
    t.indices 43402=T ∧ t.indices 43403=T+2*(N+1)*k*k ∧
    t.indices 43404=O ∧ t.indices 43405=O+2*N := by
  constructor
  · constructor <;>
      simp [prepared_index,sweepAssignments,run,applyAssignment,value,destination,
        hN,hk,hT,hO,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  · simp [prepared_index,sweepAssignments,run,applyAssignment,value,destination,
      hN,hk,hT,hO,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem cached_transfer (N k O : ℕ) (s t : MachineState) (h : Cached N k O s)
    (hi : ∀i,43500≤ i → t.indices i=s.indices i) : Cached N k O t := by
  constructor
  · exact (hi 48706 (by decide)).trans h.count
  · exact (hi 48707 (by decide)).trans h.size
  · exact (hi 48704 (by decide)).trans h.output
  · exact (hi 48711 (by decide)).trans h.outEnd
  · exact (hi 48710 (by decide)).trans h.peak
  · exact (hi 48790 (by decide)).trans h.zero

theorem return_values (radix N k O : ℕ) (s : MachineState) (h : Cached N k O s) :
    let t:=prepared radix 3 4 returnAssignments s
    t.indices 0=N ∧ t.indices 1=k ∧ t.indices 15=O ∧ t.indices 16=O+2*N ∧
    t.indices 17=O+2*N+2*k*k ∧ t.indices 18=O+2*N+2*k*k := by
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.count,h.size,h.output,h.outEnd,h.peak,h.zero]

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=sweepAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 48800≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a < 48800 := by
    rcases hx with rfl|rfl <;> simp [sweepAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem source_matrix_word (k T j : ℕ) (memory : ℕ→ℝ) (r c : Fin k) :
    NLAExactPivotDeterminantDraft.sourceMatrix k
      (NLAReferenceCauchyPencilDeterminantSweep.nodeSource k T j) memory r c=
      readComplex memory T (NLAReferenceCauchyPencilEntry.matrixEntryIndex k r.val c.val j) := by
  change readComplex memory (T+2*(j*k*k)) (r.val*k+c.val)=_
  rw [NLAOrdinaryRectangularProductWords.read_shift]
  congr 1
  unfold NLAReferenceCauchyPencilEntry.matrixEntryIndex
  ring

theorem nodeValue_output (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState)
    (h : NLAFFTClientReferenceCauchyPencilKSMatrixRoot.Output radix n k lambda K L R B ticks initial final)
    (j : ℕ) (hj : j < samples n) :
    NLAReferenceCauchyPencilDeterminantSweep.nodeValue k (productEnd n k B)
      (p0Base n k (productEnd n k B)) j final.memory=
      pencilValue n k lambda K L R j initial.memory := by
  have hMat : NLAExactPivotDeterminantDraft.sourceMatrix k
      (NLAReferenceCauchyPencilDeterminantSweep.nodeSource k (productEnd n k B) j)
        final.memory=
      fun row col : Fin k => (if row.val=col.val then (1:ℂ) else 0)-
        ksValue n k lambda K L R row.val col.val j initial.memory := by
    funext row col
    rw [source_matrix_word]
    exact h.values row.val row.isLt col.val col.isLt j hj
  unfold NLAReferenceCauchyPencilDeterminantSweep.nodeValue pencilValue
  rw [hMat,h.denominators j hj]

theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

end NLAFFTClientReferenceCauchyPencilValuesData
