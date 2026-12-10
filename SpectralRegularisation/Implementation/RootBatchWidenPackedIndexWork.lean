module

public import SpectralRegularisation.Implementation.RootBatchWidenMomentRowAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation
def packedValue (width:ℕ)(value:ℕ→ℕ→ℂ)(k:ℕ):ℂ:=value (k/width) (k%width)
theorem packed_at (width i k:ℕ)(bound:k<width)(value:ℕ→ℕ→ℂ):
    packedValue width value (i*width+k)=value i k:=by
  unfold packedValue
  have pos:0<width:=by omega
  have hd:(k+width*i)/width=i:=by simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt bound]
  have hm:(k+width*i)%width=k:=by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  rw [show i*width+k=k+width*i by ring,hd,hm]
theorem last_row_within {n m i:ℕ}(lt:i<n):i*m+m≤n*m:=by
  have h:=Nat.mul_le_mul_right m (show i+1≤n by omega)
  simpa only [Nat.add_mul,one_mul] using h
def expandedCoeff (mem:ℕ→ℝ)(B m i:ℕ)(k:ℕ):ℂ:=match k with
 |0=>1
 |j+1=>NLAPolynomialDegree.readComplex mem B (i*m+j)
def expandedGram (mem:ℕ→ℝ)(G H m i row col:ℕ):ℂ:=match row,col with
 |0,0=>(mem (H+i):ℝ)
 |0,_+1=>0
 |_+1,0=>0
 |r+1,c+1=>NLAPolynomialDegree.readComplex mem G ((i*m+r)*m+c)
end NLARootBatch.MomentEmbed
end
