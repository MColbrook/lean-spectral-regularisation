module

public import SpectralRegularisation.Implementation.RootTerminalSourceNominalsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateTailWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMaterializeXTWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMaterializeYTWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalAdjust
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAIndividualAllocatedDirectionsExecution NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAMatrixMemoryRefinement

def matrixKernels : List Program := [program headerAssignments, program (transposeSetup 110001 110027),
  NLAOrdinaryRectangularTransposeProgram.transposeProgram, program (transposeSetup 110002 110025),
  NLAOrdinaryRectangularTransposeProgram.transposeProgram]

theorem stored_transposes (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    let n:=initial.indices 0
    ∃ t f,ChainExecution matrixKernels initial t f ∧ t ≤ headerAssignments.length+2*n*(11*n+21)+45 ∧
      Persistent initial f ∧ readMatrix f.memory (xtBase initial) n=(inputX initial).transpose ∧
      readMatrix f.memory (ytBase initial) n=(inputY initial).transpose := by
  intro n
  let ready:=headerState initial
  have er:=program_correct headerAssignments {initial with pc:=0} rfl
  obtain ⟨a,x,ex,cx,px,mx,_⟩:=materialize_xt (Persistent.header initial) hn hX
  obtain ⟨b,y,ey,cy,py,my,fr⟩:=materialize_yt px hn hW
  have both:=NLARootSeedTriangularJoin.chain_append ex _ _ _ ey
  have keep:=matrix_prefix n (xtBase initial) (ytBase initial) x.memory y.memory (xt_before_yt initial)
    (fun k hk=>fr k (Or.inl hk))
  refine ⟨headerAssignments.length+1+(a+b),y,?_,?_,py,keep.trans mx,my⟩
  · exact .cons _ _ initial ready y _ _ er.1 er.2.1 both
  · change a ≤ n*(11*n+21)+22 at cx
    change b ≤ n*(11*n+21)+22 at cy
    nlinarith
end NLARootTerminalAdjust
end
