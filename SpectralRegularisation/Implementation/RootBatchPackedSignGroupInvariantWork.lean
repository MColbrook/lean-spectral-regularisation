module

public import SpectralRegularisation.Implementation.RootBatchPackedSignRowExecutionWork

@[expose] public section

/-! Terminating invariant of the physical descending decoder. Already
written rows occupy the final interval of the output array. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

structure Group where
  rows : ℕ
  bits : ℕ
  biasBase : ℕ
  output : ℕ
  biasFactor : ℝ
  signSum : ℝ
  scale : ℝ
  digit : ℕ→ℕ

def base (g : Group) := ((2^g.bits:ℕ):ℝ)
def rowValue (g : Group) (memory : ℕ→ℝ) (i : ℕ) :=
  g.scale*((g.digit i:ℝ)-memory (g.biasBase+i)-g.biasFactor*g.signSum)

structure Cursor (g : Group) (memory : ℕ→ℝ) (j : ℕ) (s : MachineState) : Prop where
  remaining : s.indices 131011=j
  bits : s.indices 131012=g.bits
  bias : s.indices 131013=g.biasBase
  output : s.indices 131014=g.output
  zero : s.indices 131022=0
  radix : s.registers 131015=base g
  width : s.registers 131016=(base g)^j
  scale : s.registers 131017=g.scale
  factor : s.registers 131010=g.biasFactor
  signs : s.registers 131005=g.signSum
  residue : s.registers 131004=(radixEncode (2^g.bits) j g.digit:ℝ)
  written : ∀ i, j ≤ i → i<g.rows → s.memory (g.output+i)=rowValue g memory i
  preserve : ∀ x,(x<g.output+j ∨ g.output+g.rows ≤ x) → s.memory x=memory x

theorem cursor_step {g : Group} {mem : ℕ→ℝ} {j : ℕ} {a f : MachineState}
    (h : Cursor g mem (j+1) a) (stop : j<g.rows) (apart : g.biasBase+g.rows≤g.output)
    (digits : ∀ i<g.rows,g.digit i<2^g.bits)
    (out : RowResult a f (dyadicSelect (a.indices 131012) (a.registers 131004) (a.registers 131016))) :
    Cursor g mem j f := by
  let selected:=dyadicSelect (a.indices 131012) (a.registers 131004) (a.registers 131016)
  have top:=top_digit g.bits j g.digit (fun i hi=>digits i (by omega))
  have pos : 0<base g:=by unfold base;positivity
  have nr : nextRow a=j:=by simp [nextRow,h.remaining]
  have dest' : dest a=g.output+j:=by simp [dest,h.output,nr]
  have pl : place a=(base g)^j:=by simp [place,h.radix,h.width,pow_succ,pos.ne']
  have sameBias : bias a=mem (g.biasBase+j):=by
    simp only [bias,h.bias,nr]
    exact h.preserve _ (Or.inl (by omega))
  have x : a.registers 131004-selected=(radixEncode (2^g.bits) j g.digit:ℝ):=by
    simpa only [selected,h.bits,h.residue,h.width,base] using top.2.1
  have d : selected/place a=(g.digit j:ℝ):=by
    simpa only [selected,h.bits,h.residue,h.width,pl,base] using top.2.2
  have write : f.memory=Function.update a.memory (g.output+j) (rowValue g mem j):=by
    simpa only [←show selected=dyadicSelect _ _ _ from rfl,dest',d,sameBias,h.scale,h.factor,h.signs,rowValue]
      using out.memory
  refine ⟨out.remaining.trans nr,?_,?_,?_,?_,?_,out.width.trans pl,?_,?_,?_,out.residue.trans x,?_,?_⟩
  · exact (out.indices 131012 (by decide) (by decide) (by decide) (by decide)).trans h.bits
  · exact (out.indices 131013 (by decide) (by decide) (by decide) (by decide)).trans h.bias
  · exact (out.indices 131014 (by decide) (by decide) (by decide) (by decide)).trans h.output
  · exact (out.indices 131022 (by decide) (by decide) (by decide) (by decide)).trans h.zero
  · exact (out.registers 131015 (by decide) (by decide) (by decide) (by decide)).trans h.radix
  · exact (out.registers 131017 (by decide) (by decide) (by decide) (by decide)).trans h.scale
  · exact (out.registers 131010 (by decide) (by decide) (by decide) (by decide)).trans h.factor
  · exact (out.registers 131005 (by decide) (by decide) (by decide) (by decide)).trans h.signs
  · intro i lo hi
    rw [write]
    by_cases eq : i=j
    · subst i;simp
    · rw [Function.update_of_ne (show g.output+i≠g.output+j by omega)]
      exact h.written i (by omega) hi
  · intro u hu
    rw [write]
    have ne : u≠g.output+j:=by omega
    simpa only [Function.update_of_ne ne] using h.preserve u (by omega)

end NLARootBatch.Packed
end
