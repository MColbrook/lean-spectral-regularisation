module

public import SpectralRegularisation.Implementation.RootBatchMixedTargetMeshErrorWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignQueryWork

@[expose] public section

/-! Query a resident packed group with an arbitrary bounded real field
vector. The input is quantized by comparisons. The machine multiplies
its signed integer words by the preprocessed columns and decodes each
output. Its time is additive in input width and output height at the
chosen precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def measuredProduct := sequenceProgram QuantArray.arrayCode query

theorem measured_product (a : MachineState) (pc : a.pc=0) (bits H rows n : ℕ) (e d : ℝ) (ep : 0<e) (dp : 0<d)
    (mat : ℕ→ℕ→ℝ) (ints : ℕ→ℕ→ℤ) (U V : ℝ)
    (one : 1≤H) (db : 2*H<2^bits) (radixSize : (4*n:ℤ)*(H:ℤ)^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<n,-(H:ℤ) ≤ ints i j ∧ ints i j≤(H:ℤ))
    (am : ∀ i<rows,∀ j<n,|mat i j-e*(ints i j:ℝ)|≤e) (ub : ∀ i<rows,∀ j<n,|e*(ints i j:ℝ)|≤U)
    (inside : ∀ j<n,-(H:ℝ)*d≤QuantArray.atWord a j ∧ QuantArray.atWord a j≤(H:ℝ)*d) (vb : ∀ j<n,|QuantArray.atWord a j|≤V)
    (first : a.indices 131074=0) (kb : a.indices 131012=bits) (mesh : a.registers 131027=d) (shift : a.registers 131028=(H:ℝ))
    (rd : a.registers 131029=(2:ℝ)^bits) (count : a.indices 131070=n)
    (apart : ∀ j<n,a.indices 131071+j*a.indices 131072<a.indices 131073)
    (colBefore : a.indices 131001+n≤a.indices 131073) (biasBefore : a.indices 131013+rows≤a.indices 131073)
    (inputs : a.indices 131002=a.indices 131073) (unit : a.registers 131009=1)
    (dim : a.indices 131000=n) (bound : a.registers 131010=(H:ℝ)) (height : a.indices 131011=rows)
    (zero : a.indices 131022=0) (radix : a.registers 131015=((2^bits:ℕ):ℝ))
    (width : a.registers 131016=((2^bits:ℕ):ℝ)^rows) (scale : a.registers 131017=e*d)
    (out : a.indices 131073+n≤a.indices 131014)
    (resident : Resident bits rows n (H:ℤ) ints (a.indices 131001) (a.indices 131013) a.memory) :
    ∃ (t : ℕ) (f : MachineState),execute measuredProduct t a=some f ∧ Halted measuredProduct f ∧
      t≤n*(7*bits+37)+rows*(7*bits+27)+9 ∧
      (∀ i<rows,|(∑ j∈Finset.range n,mat i j*QuantArray.atWord a j)-f.memory (a.indices 131014+i)|≤(n:ℝ)*(e*V+U*d)) ∧
      (∀ x,x<a.indices 131073 → f.memory x=a.memory x) := by
  obtain ⟨ta,b,ea,ha,cb,words,keep,ix,reg⟩:=QuantArray.quant_array a pc bits H d first kb mesh shift rd dp db
    (by rwa [count]) (by rwa [count])
  rw [count] at cb words
  let c:={b with pc:=0}
  let v:=fun j=>meshInt (QuantArray.atWord a j) d
  have data (j : ℕ) (hj : j<n):=component_mesh_bounds (QuantArray.atWord a j) d H dp (inside j hj)
  have col (j : ℕ) (hj : j<n) : column c j=(preparePackedMatrix bits rows n (H:ℤ) ints).columns j:=by
    obtain ⟨wc,_⟩:=resident
    change b.memory (b.indices 131001+j)=_
    rw [ix 131001 (by decide) (by decide) (by decide),keep _ (Or.inl (by omega))]
    exact wc j hj
  have vec (j : ℕ) (hj : j<n) : sign c j=(v j:ℝ):=by
    change b.registers 131009*b.memory (b.indices 131002+j)=_
    rw [reg 131009 (by decide) (by decide) (by decide),unit,one_mul,ix 131002 (by decide) (by decide) (by decide),inputs]
    exact words j hj
  have bias (i : ℕ) (hi : i<rows) : c.memory (c.indices 131013+i)=(preparePackedMatrix bits rows n (H:ℤ) ints).rowBias i:=by
    obtain ⟨_,wb⟩:=resident
    change b.memory (b.indices 131013+i)=_
    rw [ix 131013 (by decide) (by decide) (by decide),keep _ (Or.inl (by omega))]
    exact wb i hi
  have oaddr:=ix 131014 (by decide) (by decide) (by decide)
  have baddr:=ix 131013 (by decide) (by decide) (by decide)
  have space : c.indices 131013+rows≤c.indices 131014:=by change b.indices 131013+rows≤b.indices 131014;rw [baddr,oaddr];omega
  obtain ⟨tb,f,eb,hb,cc,vals,frame⟩:=packed_sign_query c rfl bits rows n (H:ℤ) ints v (by exact_mod_cast one) radixSize bounds
    (fun j hj=>⟨(data j hj).1,(data j hj).2.1⟩)
    ((ix 131000 (by decide) (by decide) (by decide)).trans dim)
    (by simpa only [Int.cast_natCast] using (reg 131010 (by decide) (by decide) (by decide)).trans bound)
    ((ix 131011 (by decide) (by decide) (by decide)).trans height)
    ((ix 131012 (by decide) (by decide) (by decide)).trans kb)
    ((ix 131022 (by decide) (by decide) (by decide)).trans zero)
    ((reg 131015 (by decide) (by decide) (by decide)).trans radix)
    ((reg 131016 (by decide) (by decide) (by decide)).trans width) space col vec bias
  have factor : c.registers 131017=e*d:=(reg 131017 (by decide) (by decide) (by decide)).trans scale
  have ptr : c.indices 131014=a.indices 131014:=oaddr
  refine ⟨_,relocateState QuantArray.arrayCode.length f,execute_sequence _ _ _ _ _ _ _ ea ha eb,halted_sequence _ _ _ hb,?_,?_,?_⟩
  · nlinarith only [cb,cc]
  · intro i hi
    have vi:=vals i hi;rw [factor,ptr] at vi
    change |_-f.memory _|≤_
    rw [vi]
    exact mixed_row_error n (mat i) (QuantArray.atWord a) (ints i) v e d U V ep.le (am i hi)
      (fun j hj=>by simpa only [mul_comm d] using (data j hj).2.2) (ub i hi) vb
  · intro x hx
    apply (frame x (Or.inl (by rw [ptr];omega))).trans
    exact keep x (Or.inl hx)

end NLARootBatch.Packed
end
