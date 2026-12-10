module

public import SpectralRegularisation.Implementation.RootComplexPairMixMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

theorem body_execute (mem c : ℕ → ℝ) (n a b stride j : ℕ) (s : MachineState)
    (hpc : s.pc=2) (hMeta : Meta n a b stride j s) (hj : j < n)
    (sep : CellSeparated n a b stride)
    (hMemory : s.memory=prefixMemory mem c a b stride j)
    (hReal : ∀r, 10 ≤ r → s.registers r=c r) :
    ∃f,execute mixProgram 45 s=some f ∧ f.pc=2 ∧ Meta n a b stride (j+1) f ∧
      f.memory=prefixMemory mem c a b stride (j+1) ∧ RegisterFrame s f := by
  let p:=preparedMix s
  let u:=calculatedMix p
  let v:=writtenMix u
  let f:=advancedMix v
  have heP:=prepare_execute s hpc (by rw [hMeta.counter,hMeta.count];exact hj) hMeta.one
  have heU:=fields_execute p rfl
  have hpMeta : Meta n a b stride j p:=prepare_meta hMeta
  have huMeta : Meta n a b stride j u:=calculate_meta hpMeta
  have hvMeta : Meta n a b stride j v:=write_meta huMeta
  have heV:=write_execute u rfl huMeta.one
  have heF:=advance_execute v rfl hvMeta.one
  have hpFrame : RegisterFrame s p:=prepare_frame s
  have huFrame : RegisterFrame p u:=calculate_frame p
  have hvFrame : RegisterFrame u v:=write_frame u
  have hfFrame : RegisterFrame v f:=advance_frame v
  have hpcells:=prefixMemory_unwritten mem c a b stride n j j sep (by omega) hj
  have hX : (⟨p.registers 0,p.registers 1⟩ : ℂ)=cell mem a stride j := by
    simpa [p,preparedMix,hMeta.counter,hMeta.first,hMeta.stride_eq,hMemory,cell,Nat.mul_comm]
      using hpcells.1
  have hY : (⟨p.registers 2,p.registers 3⟩ : ℂ)=cell mem b stride j := by
    simpa [p,preparedMix,hMeta.counter,hMeta.second,hMeta.stride_eq,hMemory,cell,Nat.mul_comm]
      using hpcells.2
  have hc : ∀r, 10 ≤ r → p.registers r=c r :=
    fun r hr => (hpFrame.registers r hr).trans (hReal r hr)
  have hFirst : mixFirst p.registers ⟨p.registers 0,p.registers 1⟩ ⟨p.registers 2,p.registers 3⟩=
      mixFirst c (cell mem a stride j) (cell mem b stride j) := by
    rw [hX,hY]
    simp only [mixFirst,hc 60 (by decide),hc 61 (by decide),hc 62 (by decide),hc 63 (by decide)]
  have hSecond : mixSecond p.registers ⟨p.registers 0,p.registers 1⟩ ⟨p.registers 2,p.registers 3⟩=
      mixSecond c (cell mem a stride j) (cell mem b stride j) := by
    rw [hX,hY]
    simp only [mixSecond,hc 64 (by decide),hc 65 (by decide),hc 66 (by decide),hc 67 (by decide)]
  obtain ⟨h4,h5,h6,h7⟩:=calculatedMix_values p
  have huMemory : u.memory=s.memory := (calculatedMix_frame p).1
  have huIndices : u.indices=p.indices := (calculatedMix_frame p).2.1
  have ha : u.indices 48502=a+stride*j := by
    simp [huIndices,p,preparedMix,hMeta.first,hMeta.counter,hMeta.stride_eq,Nat.mul_comm]
  have hb : u.indices 48503=b+stride*j := by
    simp [huIndices,p,preparedMix,hMeta.second,hMeta.counter,hMeta.stride_eq,Nat.mul_comm]
  refine ⟨f,?_,rfl,advance_meta hvMeta,?_,hpFrame.trans (huFrame.trans (hvFrame.trans hfFrame))⟩
  · exact execute_join heP (execute_join heU (execute_join heV heF))

  · change writeFour u.memory (u.indices 48502) (u.indices 48503)
      (u.registers 4) (u.registers 5) (u.registers 6) (u.registers 7)=_
    rw [huMemory,hMemory,ha,hb,h4,h5,h6,h7,hFirst,hSecond]
    rfl

end NLARootComplexPairMix
end
