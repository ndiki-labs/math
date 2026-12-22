module
import all OddFanTheta

namespace Erdos556External.OddFanEmbed
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice ActualOddBase
open OddFanThetaProof OddFanThetaTrace OddFanMin
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p q δ : Nat}

omit [Fintype V] in
private theorem ambient {D : Set V} {z : V} (single : D={z}) {d : Nat}
    (R : Path G.Adj (d+1)) (away : ∀ i,R.vertex i≠z) :
    ∃ S : Path (G.induce Dᶜ).Adj (d+1),∀ i,(S.vertex i).val=R.vertex i := by
  let S : Path (G.induce Dᶜ).Adj (d+1) := {
    vertex:=fun i=>⟨R.vertex i,by rw [single];exact away i⟩
    injective:=fun _ _ h=>R.injective (congrArg Subtype.val h)
    step:=fun i=>R.step i }
  exact ⟨S,fun _=>rfl⟩

theorem impossible {rim credit floor : Nat} (minimum : ∀ x,δ≤degree G.Adj x)
    (margin : Fintype.card V+credit≤4*δ) (stock : floor≤δ)
    (absent : ¬(labelled G).HasCycleLength (rim+1))
    {D : Set V} {z : V} (single : D={z})
    (P : Path (G.induce Dᶜ).Adj (p+1)) (Q : Path (G.induce Dᶜ).Adj (q+1))
    (link : G.Adj (P.vertex 0).val (P.vertex (Fin.last p)).val)
    (base : G.Adj (P.vertex 0).val z) (tip : G.Adj (P.vertex (Fin.last p)).val z)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P (rim-p)) (short : Shortest P Q)
    (i j : Fin (p+1)) (enter : G.Adj (P.vertex i).val (Q.vertex 0).val)
    (leave : G.Adj (Q.vertex (Fin.last q)).val (P.vertex j).val)
    (room : p+q≤40) {g : Nat} (gap : i.val+g=j.val)
    (paid : Paid p q i.val g rim credit floor) : False := by
  let v (t : Nat) := if h:t<p+1 then (P.vertex ⟨t,h⟩).val else
    if k:t<p+q+2 then (Q.vertex ⟨t-(p+1),by omega⟩).val else z
  have onP (a : Fin (p+1)) : v a.val=(P.vertex a).val := by
    unfold v
    rw [dite_eq_left a.isLt]
  have onQ (a : Fin (q+1)) : v (p+1+a.val)=(Q.vertex a).val := by
    unfold v
    rw [dite_eq_right (show ¬p+1+a.val<p+1 by omega),dite_eq_left (by omega : p+1+a.val<p+q+2)]
    exact congrArg (fun u=>(Q.vertex u).val) (Fin.ext (by simp))
  have onZ : v (p+q+2)=z := by
    unfold v
    rw [dite_eq_right (by omega),dite_eq_right (by omega)]
  have before (a : Nat) (ha : a<p+1) : v a=(P.vertex ⟨a,ha⟩).val := onP ⟨a,ha⟩
  have after (a : Nat) (lo : p+1≤a) (hi : a<p+q+2) : v a=(Q.vertex ⟨a-(p+1),by omega⟩).val := by
    unfold v
    rw [dite_eq_right (by omega),dite_eq_left hi]
  have live (x : ↥(Dᶜ)) : x.val≠z := by
    have h : x.val∉D:=x.property
    intro eq
    apply h
    exact eq.symm ▸ (show z∈D by rw [single];simp)
  have inj : ∀ a b,a<p+q+3→b<p+q+3→v a=v b→a=b := by
    intro a b ha hb e
    unfold v at e
    split_ifs at e
    · exact congrArg Fin.val (P.injective (Subtype.ext e))
    · exact (apart _ _ (Subtype.ext e)).elim
    · exact (live _ e).elim
    · exact (apart _ _ (Subtype.ext e.symm)).elim
    · have indices:=congrArg Fin.val (Q.injective (Subtype.ext e))
      change a-(p+1)=b-(p+1) at indices
      omega
    · exact (live _ e).elim
    · exact (live _ e.symm).elim
    · exact (live _ e.symm).elim
    omega
  have blocked {w : Nat→V} (same : ∀ t,t<p+q+3→w t=v t) : Blocked G p q rim w := by
    refine ⟨absent,?_,?_⟩
    · intro d pos bound R first last away
      rw [same _ (by omega),show v 0=(P.vertex 0).val from onP 0] at first
      rw [same _ (by omega),show v p=(P.vertex (Fin.last p)).val from onP (Fin.last p)] at last
      rw [same _ (by omega),onZ] at away
      obtain ⟨S,real⟩:=ambient single R away
      let viable (n : Nat) := ∃ T : Path (G.induce Dᶜ).Adj (n+1),T.vertex 0=P.vertex 0 ∧
          T.vertex (Fin.last n)=P.vertex (Fin.last p)
      have hit : viable d :=
        ⟨S,Subtype.ext ((real 0).trans first),Subtype.ext ((real (Fin.last d)).trans last)⟩
      apply noGrowth
      refine ⟨d-p,by omega,by omega,?_⟩
      change viable (p+(d-p))
      rwa [show p+(d-p)=d by omega]
    intro d pos bound R first last away free
    rw [same _ (by omega),show v (p+1)=(Q.vertex 0).val from onQ 0] at first
    rw [same _ (by omega),show v (p+q+1)=(Q.vertex (Fin.last q)).val by
      rw [show p+q+1=p+1+(Fin.last q).val by simp;omega,onQ]] at last
    rw [same _ (by omega),onZ] at away
    obtain ⟨S,real⟩:=ambient single R away
    apply short d pos bound S (Subtype.ext ((real 0).trans first))
      (Subtype.ext ((real (Fin.last d)).trans last))
    intro a b e
    exact free a b ((same _ (by omega)).trans ((onP a).trans
      ((congrArg Subtype.val e).trans (real b))))
  have board : Board G v p q δ rim credit floor := by
    refine ⟨room,minimum,inj,?_,margin,stock⟩
    intro w cap m code sz agree one graph cert
    exact contradiction (blocked agree) sz one graph cert
  have forward {n : Nat} (R : Path (G.induce Dᶜ).Adj (n+1))
      (a b : Fin (n+1)) (next : a.val+1=b.val) :
      G.Adj (R.vertex a).val (R.vertex b).val := by
    let t : Fin n := ⟨a.val,by omega⟩
    have f : a=t.castSucc := Fin.ext rfl
    have h : b=t.succ := Fin.ext next.symm
    rw [f,h];exact R.step t
  apply paid board
  intro a b sa sb valid
  rcases valid with ⟨next,lt⟩|⟨next,h,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,lastEq⟩|⟨rfl,rfl⟩|⟨eq,rfl⟩
  · rw [before a (by omega),before _ lt]
    exact forward P _ _ next
  · rw [after a h (by omega),after b (by omega) (by omega)]
    exact forward Q _ _ (by dsimp;omega)
  · rw [onP i,show v (p+1)=(Q.vertex 0).val from onQ 0]
    exact enter
  · rw [gap,onP j,show p+q+1=p+1+(Fin.last q).val by simp;omega,onQ]
    exact leave.symm
  · rw [lastEq,show v 0=(P.vertex 0).val from onP 0,show v p=(P.vertex (Fin.last p)).val from onP (Fin.last p)]
    exact link
  · rw [onZ,show v 0=(P.vertex 0).val from onP 0]
    exact base
  rw [eq,onZ,show v p=(P.vertex (Fin.last p)).val from onP (Fin.last p)]
  exact tip

#print axioms impossible
end Erdos556External.OddFanEmbed
