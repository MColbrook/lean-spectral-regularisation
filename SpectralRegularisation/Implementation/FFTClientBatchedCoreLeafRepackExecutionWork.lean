module

/- Attributed source port of BatchedCoreLeafRepackExecutionWork; original pinned source SHA256 fb61912325e7bee106318c01888608945bc8807c093690bc2bebedb3c0ca4d61. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackExecution
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData
open NLAFFTClientBatchedCoreLeafRepackProgram NLAFFTClientBatchedCoreLeafRepackCode NLAFFTClientBatchedCoreLeafRepackCache
open NLAFFTClientBatchedCoreLeafRepackPreparation NLAFFTClientBatchedCoreLeafRepackCalls

def Copies (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  NLAStridedRowCopyData.Copied initial memory L.halfPrecision (twicePrecision L)
    L.left (leftDestination L) (leftRows L) L.halfPrecision ∧
  NLAStridedRowCopyData.Copied initial memory L.halfPrecision (twicePrecision L)
    L.right (rightDestination L) (rightRows L) L.halfPrecision

def repackClock (L : Layout) : ℕ := (leftRows L+rightRows L)*(12*L.halfPrecision+16)+115

theorem repackProgram_correct (L : Layout)
    (hLeft : L.left+leftRows L*(2*L.halfPrecision)≤L.buffer)
    (hRight : L.right+rightRows L*(2*L.halfPrecision)≤L.buffer)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ ticks t,execute repackProgram ticks s=some t ∧ Halted repackProgram t ∧
      t.pc=address 7 ∧ ticks≤repackClock L ∧ Ready L t ∧ Inputs (leafLayout L) t ∧
      Copies L s.memory t.memory ∧
      (∀ z,z<L.buffer ∨ leafBuffer L≤z → t.memory z=s.memory z) ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  have hOrder:=destinations_ordered L
  have hFreshRight : L.buffer≤rightDestination L :=hOrder.1.le.trans hOrder.2.1
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=prefix_execute L s hpc hi
  obtain ⟨tb,b,eb,pb,hb,cb,ub,mb,ib,rb⟩:=left_execute L hLeft a pa ha
  obtain ⟨tc,c,ec,pc,hc,cc,uc,mc,ic,rc⟩:=right_execute L (hRight.trans hFreshRight) b pb hb
  obtain ⟨t,et,hh,pt,ht,hInput,mt,rt,it⟩:=return_execute L c pc hc
  have he : execute repackProgram (33+(tb+(tc+16))) s=some t := by
    rw [execute_add,ea,Option.bind_some,execute_add,eb,Option.bind_some,execute_add,ec,Option.bind_some]
    exact et
  have hPrefix : ∀ z,z<L.buffer → t.memory z=s.memory z := by
    intro z hz
    exact (congrFun mt z).trans ((mc z (Or.inl (lt_of_lt_of_le hz hFreshRight))).trans
      ((mb z (Or.inl hz)).trans (congrFun ma z)))
  have hCopies : Copies L s.memory t.memory := by
    constructor
    · intro row hr z hz
      have hM:=Nat.mul_le_mul_right (2*twicePrecision L) (show row+1≤leftRows L by omega)
      have hZ : z<2*twicePrecision L :=lt_of_lt_of_le hz (by dsimp only [twicePrecision];omega)
      have hEnd : leftDestination L+row*(2*twicePrecision L)+z<rightDestination L := by
        rw [←left_destination_end L]
        nlinarith only [hM,hZ]
      exact (congrFun mt _).trans ((mc _ (Or.inl hEnd)).trans ((ub row hr z hz).trans (congrFun ma _)))
    · intro row hr z hz
      have hM:=Nat.mul_le_mul_right (2*L.halfPrecision) (show row+1≤rightRows L by omega)
      have hSource : L.right+row*(2*L.halfPrecision)+z<L.buffer := by
        nlinarith only [hM,hz,hRight]
      exact (congrFun mt _).trans ((uc row hr z hz).trans
        ((mb _ (Or.inl hSource)).trans (congrFun ma _)))
  refine ⟨_,t,he,hh,pt,?_,ht,hInput,hCopies,?_,?_,?_⟩
  · dsimp only [repackClock]
    nlinarith only [cb,cc]
  · intro z hz
    rcases hz with hz|hz
    · exact hPrefix z hz
    · have hEnd : rightDestination L+rightRows L*(2*twicePrecision L)≤z :=hOrder.2.2.trans hz
      have hR : rightDestination L≤z :=by omega
      exact (congrFun mt z).trans ((mc z (Or.inr hEnd)).trans ((mb z (Or.inr hR)).trans (congrFun ma z)))
  · intro i his
    exact (it i his).trans ((ic i his).trans ((ib i his).trans (ia i his)))
  · intro i his
    exact (congrFun rt i).trans ((rc i his).trans ((rb i his).trans (congrFun ra i)))

end NLAFFTClientBatchedCoreLeafRepackExecution
