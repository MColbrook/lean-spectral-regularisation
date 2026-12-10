module

public import SpectralRegularisation.Implementation.RootBatchPhysicalRealTableWork

@[expose] public section

/-! A complete real-group batch transform, including quantization,
precomputation, sign-scale recovery, and a query leaving the tables
available for later iterations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather
  NLARootLocalStagePotential NLAResolventTrueVectors

def realSignedQuery := sequenceProgram realTable signedQuery

theorem real_table_indices {s t : MachineState} {k : ℕ} (ex : execute realTable k s=some t) (i : ℕ)
    (hi : i∈[131000,131001,131002,131011,131012,131013,131014,131022,131023]) : t.indices i=s.indices i := by
  apply execute_keeps_index realTable i k s t _ ex
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide

theorem real_table_registers {s t : MachineState} {k : ℕ} (ex : execute realTable k s=some t) (i : ℕ)
    (hi : i∈[131010,131015,131016,131024]) : t.registers i=s.registers i := by
  apply NLARealRegisterFrames.execute_keeps_real realTable i k s t _ ex
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> unfold NLARealRegisterFrames.programKeepsReal <;> decide

theorem from_real_words {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (initial signed : MachineState) (ticks : ℕ) (sg : Signed p D z initial signed ticks)
    (s : MachineState) (pc : s.pc=0) (side : Bool) (bits H rows : ℕ) (e : ℝ) (ep : 0<e)
    (H1 : 1≤H) (db : 2*H<2^bits) (radixSize : (4*n:ℤ)*(H:ℤ)^2<(2^bits:ℕ))
    (qfirst : s.indices 131074=0) (qb : s.indices 131012=bits) (qe : s.registers 131027=e)
    (qh : s.registers 131028=(H:ℝ)) (qd : s.registers 131029=(2:ℝ)^bits) (count : s.indices 131070=rows*n)
    (rawBefore : ∀ i<rows*n,s.indices 131071+i*s.indices 131072<s.indices 131073)
    (range : ∀ i<rows*n,-(H:ℝ)*e≤QuantArray.atWord s i ∧ QuantArray.atWord s i≤(H:ℝ)*e)
    (first : s.indices 131045=0) (height : s.indices 131040=rows) (dim : s.indices 131041=n)
    (hH : s.registers 131042=(H:ℝ)) (rd : s.registers 131041=((2^bits:ℕ):ℝ))
    (src : s.indices 131042=s.indices 131073) (apart : s.indices 131073+rows*n≤s.indices 131043)
    (out : s.indices 131043+rows≤s.indices 131044)
    (dn : s.indices 131000=n) (qhgt : s.indices 131011=rows) (zero : s.indices 131022=0)
    (biasWord : s.registers 131010=(H:ℝ)) (radix : s.registers 131015=((2^bits:ℕ):ℝ))
    (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows) (scale : s.registers 131024=e)
    (cp : s.indices 131001=s.indices 131044) (bp : s.indices 131013=s.indices 131043)
    (endPtr : s.indices 131014=s.indices 131044+n)
    (sr : s.indices 131002+n≤s.indices 131073) (sn : s.indices 131023<s.indices 131073)
    (raw : ∀ j<n,s.memory (s.indices 131002+j)=signed.memory (rawSignBase side n initial+j))
    (nom : s.memory (s.indices 131023)=signed.memory (nominalSignBase side n initial)) :
    ∃ t g,execute realSignedQuery t s=some g ∧ Halted realSignedQuery g ∧
      t≤rows*n*(7*bits+26)+4*rows+n*(15*rows+12)+11*n+rows*(7*bits+27)+24 ∧
      (∀ i<rows,g.memory (s.indices 131014+i)=∑ j∈Finset.range n,(e*(tableInteger n s e i j:ℝ))*
        signed.memory (nominalSignBase side n initial+j)) ∧
      Resident bits rows n (H:ℤ) (tableInteger n s e) (s.indices 131044) (s.indices 131043) g.memory ∧
      (∀ i<rows,∀ j<n,|QuantArray.atWord s (i*n+j)-(tableInteger n s e i j:ℝ)*e|≤e) := by
  obtain ⟨t,mid,ex,hm,c,res,good,fr⟩:=install_real_table s pc bits H rows n e ep db qfirst qb qe qh qd count
    rawBefore range first height dim hH rd src apart out
  let b:={mid with pc:=0}
  have ix (i : ℕ) (hi : i∈[131000,131001,131002,131011,131012,131013,131014,131022,131023]) :
      b.indices i=s.indices i:=real_table_indices ex i hi
  have rg (i : ℕ) (hi : i∈[131010,131015,131016,131024]) : b.registers i=s.registers i:=real_table_registers ex i hi
  have bc : b.indices 131001=s.indices 131044:=(ix _ (by decide)).trans cp
  have bb : b.indices 131013=s.indices 131043:=(ix _ (by decide)).trans bp
  have bo : b.indices 131014=s.indices 131014:=ix _ (by decide)
  have rc : Resident bits rows n (H:ℤ) (tableInteger n s e) (b.indices 131001) (b.indices 131013) b.memory:=by
    rw [bc,bb];exact res
  obtain ⟨u,last,run,h,clk,val,cache,_⟩:=query_resident p D z initial signed ticks sg b rfl side bits rows (H:ℤ) _
    (by exact_mod_cast H1) radixSize (fun i ir j jn=>⟨(good i ir j jn).1,(good i ir j jn).2.1⟩)
    ((ix _ (by decide)).trans dn) ((ix _ (by decide)).trans qhgt) ((ix _ (by decide)).trans qb) ((ix _ (by decide)).trans zero)
    (by simpa only [Int.cast_natCast] using (rg _ (by decide)).trans biasWord)
    ((rg _ (by decide)).trans radix) ((rg _ (by decide)).trans width) rc (by rw [bc,bo,endPtr]) (by rw [bb,bo,endPtr];omega)
    (fun j hj=>by rw [ix 131002 (by decide),show b.memory (s.indices 131002+j)=s.memory _ from fr _ (by omega)];exact raw j hj)
    (by rw [ix 131023 (by decide)];exact (fr _ sn).trans nom)
  have all:=execute_sequence realTable signedQuery s mid last t u ex hm run
  have stop:=halted_sequence realTable signedQuery last h
  refine ⟨_,_,all,stop,by omega,?_,?_,fun i hi j hj=>(good i hi j hj).2.2⟩
  · intro i hi
    simpa only [relocateState,bo,rg 131024 (by decide),scale] using val i hi
  · rw [bc,bb] at cache;exact cache

end NLARootBatch.Packed
end
