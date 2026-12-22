module
import all C36ShortFourRows
import all C36PathGrowth

namespace Erdos556External.C36ShortBridgeRoute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

private theorem arms {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (x y a b : Outside P)
    (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (left : C36ShortFourRows.Left G P long x a) (right : C36ShortFourRows.Right G P long y b) :
    ∃ u v,(u=x.val ∨ u=P.vertex ⟨1,by omega⟩) ∧ (v=y.val ∨ v=P.vertex ⟨2,by omega⟩) ∧
      G.Adj (P.vertex ⟨0,by omega⟩) u ∧ G.Adj u a.val ∧ G.Adj b.val v ∧ G.Adj v (P.vertex ⟨3,by omega⟩) := by
  rcases left with la|la <;> rcases right with rb|rb
  · exact ⟨x.val,P.vertex ⟨2,by omega⟩,Or.inl rfl,Or.inr rfl,first,la,rb.symm,P.step ⟨2,by omega⟩⟩
  · exact ⟨x.val,y.val,Or.inl rfl,Or.inl rfl,first,la,rb.symm,last⟩
  · exact ⟨P.vertex ⟨1,by omega⟩,P.vertex ⟨2,by omega⟩,Or.inr rfl,Or.inr rfl,
      P.step ⟨0,by omega⟩,la,rb.symm,P.step ⟨2,by omega⟩⟩
  exact ⟨P.vertex ⟨1,by omega⟩,y.val,Or.inr rfl,Or.inl rfl,P.step ⟨0,by omega⟩,la,rb.symm,last⟩

private theorem old_distinct {V : Type u} {p : Nat} {edge : V→V→Prop}
    (P : Path edge (p+1)) (i j : Fin (p+1)) (ne : i.val≠j.val) : P.vertex i≠P.vertex j :=
  fun equal=>ne (congrArg Fin.val (P.injective equal))

theorem one {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p)
    (x y a z b : Outside P) (different : x.val≠y.val)
    (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (left : C36ShortFourRows.Left G P (by omega) x a) (right : C36ShortFourRows.Right G P (by omega) y b)
    (apartX : ∀ q∈[a,z,b],x.val≠q.val) (apartY : ∀ q∈[a,z,b],y.val≠q.val)
    (az : a.val≠z.val) (ab : a.val≠b.val) (zb : z.val≠b.val)
    (azEdge : G.Adj a.val z.val) (zbEdge : G.Adj z.val b.val) :
    C36PathGrowth.ExtendsShort P := by
  let i₀ : Fin (p+1) := ⟨0,by omega⟩
  let i₁ : Fin (p+1) := ⟨1,by omega⟩
  let i₂ : Fin (p+1) := ⟨2,by omega⟩
  let i₃ : Fin (p+1) := ⟨3,by omega⟩
  obtain ⟨u,v,uSide,vSide,pu,ua,bv,vp⟩ := arms G P (by omega) x y a b first last left right
  change u=x.val ∨ u=P.vertex i₁ at uSide
  change v=y.val ∨ v=P.vertex i₂ at vSide
  have outsideU (i : Fin (p+1)) (ne : i.val≠1) : P.vertex i≠u := by
    rcases uSide with rfl|rfl
    · exact x.property i
    exact old_distinct P i i₁ ne
  have outsideV (i : Fin (p+1)) (ne : i.val≠2) : P.vertex i≠v := by
    rcases vSide with rfl|rfl
    · exact y.property i
    exact old_distinct P i i₂ ne
  have uv : u≠v := by
    rcases uSide with rfl|rfl <;> rcases vSide with rfl|rfl
    · exact different
    · exact (x.property i₂).symm
    · exact y.property i₁
    exact old_distinct P i₁ i₂ (by change 1≠2;decide)
  have freshU (q : Outside P) (mem : q∈[a,z,b]) : u≠q.val := by
    rcases uSide with rfl|rfl
    · exact apartX q mem
    exact q.property i₁
  have freshV (q : Outside P) (mem : q∈[a,z,b]) : q.val≠v := by
    rcases vSide with rfl|rfl
    · exact (apartY q mem).symm
    exact (q.property i₂).symm
  have lastOld (q : Outside P) : q.val≠P.vertex i₃ := (q.property i₃).symm
  have firstOld (q : Outside P) : P.vertex i₀≠q.val := q.property i₀
  let route := [P.vertex i₀,u,a.val,z.val,b.val,v,P.vertex i₃]
  have once : route.Nodup := by
    simp [route,List.nodup_cons,outsideU i₀ (by change 0≠1;decide),outsideV i₀ (by change 0≠2;decide),
      (outsideU i₃ (by change 3≠1;decide)).symm,(outsideV i₃ (by change 3≠2;decide)).symm,uv,az,ab,zb,
      old_distinct P i₀ i₃ (by change 0≠3;decide),firstOld,lastOld,
      freshU a (by simp), freshU z (by simp), freshU b (by simp),
      freshV a (by simp), freshV z (by simp), freshV b (by simp)]
  have chain : Erdos556Splices.Chain G.Adj route := .cons pu (.cons ua (.cons azEdge (.cons zbEdge (.cons bv (.cons vp (.single _))))))
  let T : Path G.Adj 7 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
  apply C36PathGrowth.replace_prefix long (by decide : 4≤6) (by decide : 6≤7) P T rfl rfl
  intro i high j equal
  have mem : T.vertex j∈route := List.getElem_mem _
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h
  · exact old_distinct P i i₀ (by dsimp [i₀];omega) (equal.trans h)
  · exact outsideU i (by omega) (equal.trans h)
  · exact a.property i (equal.trans h)
  · exact z.property i (equal.trans h)
  · exact b.property i (equal.trans h)
  · exact outsideV i (by omega) (equal.trans h)
  exact old_distinct P i i₃ (by dsimp [i₃];omega) (equal.trans h)

#print axioms one

theorem two {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p)
    (x y a z w b : Outside P) (different : x.val≠y.val)
    (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (left : C36ShortFourRows.Left G P (by omega) x a) (right : C36ShortFourRows.Right G P (by omega) y b)
    (apartX : ∀ q∈[a,z,w,b],x.val≠q.val) (apartY : ∀ q∈[a,z,w,b],y.val≠q.val)
    (az : a.val≠z.val) (ab : a.val≠b.val) (zb : z.val≠b.val)
    (aw : a.val≠w.val) (zw : z.val≠w.val) (wb : w.val≠b.val)
    (azEdge : G.Adj a.val z.val) (zwEdge : G.Adj z.val w.val) (wbEdge : G.Adj w.val b.val) :
    C36PathGrowth.ExtendsShort P := by
  let i₀ : Fin (p+1) := ⟨0,by omega⟩
  let i₁ : Fin (p+1) := ⟨1,by omega⟩
  let i₂ : Fin (p+1) := ⟨2,by omega⟩
  let i₃ : Fin (p+1) := ⟨3,by omega⟩
  obtain ⟨u,v,uSide,vSide,pu,ua,bv,vp⟩ := arms G P (by omega) x y a b first last left right
  change u=x.val ∨ u=P.vertex i₁ at uSide
  change v=y.val ∨ v=P.vertex i₂ at vSide
  have outsideU (i : Fin (p+1)) (ne : i.val≠1) : P.vertex i≠u := by
    rcases uSide with rfl|rfl
    · exact x.property i
    exact old_distinct P i i₁ ne
  have outsideV (i : Fin (p+1)) (ne : i.val≠2) : P.vertex i≠v := by
    rcases vSide with rfl|rfl
    · exact y.property i
    exact old_distinct P i i₂ ne
  have uv : u≠v := by
    rcases uSide with rfl|rfl <;> rcases vSide with rfl|rfl
    · exact different
    · exact (x.property i₂).symm
    · exact y.property i₁
    exact old_distinct P i₁ i₂ (by change 1≠2;decide)
  have freshU (q : Outside P) (mem : q∈[a,z,w,b]) : u≠q.val := by
    rcases uSide with rfl|rfl
    · exact apartX q mem
    exact q.property i₁
  have freshV (q : Outside P) (mem : q∈[a,z,w,b]) : q.val≠v := by
    rcases vSide with rfl|rfl
    · exact (apartY q mem).symm
    exact (q.property i₂).symm
  have lastOld (q : Outside P) : q.val≠P.vertex i₃ := (q.property i₃).symm
  have firstOld (q : Outside P) : P.vertex i₀≠q.val := q.property i₀
  let route := [P.vertex i₀,u,a.val,z.val,w.val,b.val,v,P.vertex i₃]
  have once : route.Nodup := by
    simp [route,List.nodup_cons,outsideU i₀ (by change 0≠1;decide),outsideV i₀ (by change 0≠2;decide),
      (outsideU i₃ (by change 3≠1;decide)).symm,(outsideV i₃ (by change 3≠2;decide)).symm,uv,az,ab,zb,
      old_distinct P i₀ i₃ (by change 0≠3;decide),firstOld,lastOld,
      freshU a (by simp), freshU z (by simp), freshU b (by simp),
    aw,zw,wb,
      freshV a (by simp), freshV z (by simp), freshV b (by simp), freshU w (by simp), freshV w (by simp)]
  have chain : Erdos556Splices.Chain G.Adj route := .cons pu (.cons ua (.cons azEdge (.cons zwEdge (.cons wbEdge (.cons bv (.cons vp (.single _)))))))
  let T : Path G.Adj 8 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
  apply C36PathGrowth.replace_prefix long (by decide : 4≤7) (by decide : 7≤7) P T rfl rfl
  intro i high j equal
  have mem : T.vertex j∈route := List.getElem_mem _
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h
  · exact old_distinct P i i₀ (by dsimp [i₀];omega) (equal.trans h)
  · exact outsideU i (by omega) (equal.trans h)
  · exact a.property i (equal.trans h)
  · exact z.property i (equal.trans h)
  · exact w.property i (equal.trans h)
  · exact b.property i (equal.trans h)
  · exact outsideV i (by omega) (equal.trans h)
  exact old_distinct P i i₃ (by dsimp [i₃];omega) (equal.trans h)

#print axioms two

end Erdos556External.C36ShortBridgeRoute
