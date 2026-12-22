module
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r316 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),30910269456⟩,⟨(1,5),31712368656⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31010931216⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(4,6),2,495152628240⟩]⟩]⟩
private theorem ready316 : r316.valid (C28ChordBounds.chord 10141282173668626891374116208642)=true :=
  C28LongCover.complete r316 (C28ChordBounds.chord 10141282173668626891374116208642) (by decide +kernel) (C28LongCover.check_sound r316 (by decide +kernel))
theorem value316 : Target.{u} 7 10141282173668626891374116208642 10141436919715339448345685131502 :=
  C26LongNumeric.leaf r316 (by decide) (by decide) ready316 (by decide +kernel) (by decide +kernel)
private def r317 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),30889366656⟩,⟨(0,5),31710201216⟩,⟨(1,2),31763671056⟩,⟨(1,4),30910269456⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31717671696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready317 : r317.valid (C28ChordBounds.chord 10141282173668626891305397256194)=true :=
  C28LongCover.complete r317 (C28ChordBounds.chord 10141282173668626891305397256194) (by decide +kernel) (C28LongCover.check_sound r317 (by decide +kernel))
theorem value317 : Target.{u} 7 10141282173668626891305397256194 10141436919715339448345685655790 :=
  C26LongNumeric.leaf r317 (by decide) (by decide) ready317 (by decide +kernel) (by decide +kernel)
private def r318 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready318 : r318.valid (C28ChordBounds.chord 10141282173668590862233501958146)=true :=
  C28LongCover.complete r318 (C28ChordBounds.chord 10141282173668590862233501958146) (by decide +kernel) (C28LongCover.check_sound r318 (by decide +kernel))
theorem value318 : Target.{u} 7 10141282173668590862233501958146 10141436919715330440802834055394 :=
  C26LongNumeric.leaf r318 (by decide) (by decide) ready318 (by decide +kernel) (by decide +kernel)
private def r319 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩]⟩
private theorem ready319 : r319.valid (C28ChordBounds.chord 10141282173668599869432756699138)=true :=
  C28LongCover.complete r319 (C28ChordBounds.chord 10141282173668599869432756699138) (by decide +kernel) (C28LongCover.check_sound r319 (by decide +kernel))
theorem value319 : Target.{u} 7 10141282173668599869432756699138 10141436919715339448002088796386 :=
  C26LongNumeric.leaf r319 (by decide) (by decide) ready319 (by decide +kernel) (by decide +kernel)
private def r320 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31760593536⟩,⟨(0,3),31763538816⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready320 : r320.valid (C28ChordBounds.chord 10141282173668590862233503006722)=true :=
  C28LongCover.complete r320 (C28ChordBounds.chord 10141282173668590862233503006722) (by decide +kernel) (C28LongCover.check_sound r320 (by decide +kernel))
theorem value320 : Target.{u} 7 10141282173668590862233503006722 10141436919715339448002089844962 :=
  C26LongNumeric.leaf r320 (by decide) (by decide) ready320 (by decide +kernel) (by decide +kernel)
private def r321 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31760859936⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),2,508167799680⟩]⟩]⟩
private theorem ready321 : r321.valid (C28ChordBounds.chord 10141282173668590862233501958150)=true :=
  C28LongCover.complete r321 (C28ChordBounds.chord 10141282173668590862233501958150) (by decide +kernel) (C28LongCover.check_sound r321 (by decide +kernel))
theorem value321 : Target.{u} 7 10141282173668590862233501958150 10141436919715339448002088796390 :=
  C26LongNumeric.leaf r321 (by decide) (by decide) ready321 (by decide +kernel) (by decide +kernel)
private def r322 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31760593536⟩,⟨(0,3),31763538816⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31760859936⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready322 : r322.valid (C28ChordBounds.chord 10141282173668590862233503006726)=true :=
  C28LongCover.complete r322 (C28ChordBounds.chord 10141282173668590862233503006726) (by decide +kernel) (C28LongCover.check_sound r322 (by decide +kernel))
theorem value322 : Target.{u} 7 10141282173668590862233503006726 10141436919715339448002089844966 :=
  C26LongNumeric.leaf r322 (by decide) (by decide) ready322 (by decide +kernel) (by decide +kernel)
private def r323 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),31760466816⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,2),(1,4),2,508174807680⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready323 : r323.valid (C28ChordBounds.chord 10141282173668590862302221434882)=true :=
  C28LongCover.complete r323 (C28ChordBounds.chord 10141282173668590862302221434882) (by decide +kernel) (C28LongCover.check_sound r323 (by decide +kernel))
theorem value323 : Target.{u} 7 10141282173668590862302221434882 10141436919715294412074531422374 :=
  C26LongNumeric.leaf r323 (by decide) (by decide) ready323 (by decide +kernel) (by decide +kernel)
private def r324 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31812896016⟩,⟨(3,7),32266917216⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282645856⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready324 : r324.valid (C28ChordBounds.chord 10141282173668590862302221434946)=true :=
  C28LongCover.complete r324 (C28ChordBounds.chord 10141282173668590862302221434946) (by decide +kernel) (C28LongCover.check_sound r324 (by decide +kernel))
theorem value324 : Target.{u} 7 10141282173668590862302221434946 10141436919715294412074531422438 :=
  C26LongNumeric.leaf r324 (by decide) (by decide) ready324 (by decide +kernel) (by decide +kernel)
private def r325 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),31760466816⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩]⟩
private theorem ready325 : r325.valid (C28ChordBounds.chord 10141282173668599869501476175874)=true :=
  C28LongCover.complete r325 (C28ChordBounds.chord 10141282173668599869501476175874) (by decide +kernel) (C28LongCover.check_sound r325 (by decide +kernel))
theorem value325 : Target.{u} 7 10141282173668599869501476175874 10141436919715303419273786163430 :=
  C26LongNumeric.leaf r325 (by decide) (by decide) ready325 (by decide +kernel) (by decide +kernel)
private def r326 : Rule 7 := ⟨1,1985229328,6,7754802,2,7,[⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31812896016⟩,⟨(3,7),32264967696⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(4,6),2,509292479760⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready326 : r326.valid (C28ChordBounds.chord 10141282173668590862302225629186)=true :=
  C28LongCover.complete r326 (C28ChordBounds.chord 10141282173668590862302225629186) (by decide +kernel) (C28LongCover.check_sound r326 (by decide +kernel))
theorem value326 : Target.{u} 7 10141282173668590862302225629186 10141436919715303419273790357734 :=
  C26LongNumeric.leaf r326 (by decide) (by decide) ready326 (by decide +kernel) (by decide +kernel)
private def r327 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),31760466816⟩,⟨(0,4),31760462976⟩,⟨(0,6),30939371136⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31010931216⟩,⟨(4,6),30908376336⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,2),(1,4),2,508174807680⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready327 : r327.valid (C28ChordBounds.chord 10141282173668626891099240398850)=true :=
  C28LongCover.complete r327 (C28ChordBounds.chord 10141282173668626891099240398850) (by decide +kernel) (C28LongCover.check_sound r327 (by decide +kernel))
theorem value327 : Target.{u} 7 10141282173668626891099240398850 10141436919715339448070809321702 :=
  C26LongNumeric.leaf r327 (by decide) (by decide) ready327 (by decide +kernel) (by decide +kernel)
private def r328 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready328 : r328.valid (C28ChordBounds.chord 10141282173668590862233502482434)=true :=
  C28LongCover.complete r328 (C28ChordBounds.chord 10141282173668590862233502482434) (by decide +kernel) (C28LongCover.check_sound r328 (by decide +kernel))
theorem value328 : Target.{u} 7 10141282173668590862233502482434 10141436917354156206017511948514 :=
  C26LongNumeric.leaf r328 (by decide) (by decide) ready328 (by decide +kernel) (by decide +kernel)
private def r330 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,3),31763600256⟩,⟨(0,4),31760524416⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready330 : r330.valid (C28ChordBounds.chord 10141282173668590862302221959170)=true :=
  C28LongCover.complete r330 (C28ChordBounds.chord 10141282173668590862302221959170) (by decide +kernel) (C28LongCover.check_sound r330 (by decide +kernel))
theorem value330 : Target.{u} 7 10141282173668590862302221959170 10141436919715339447521054032098 :=
  C26LongNumeric.leaf r330 (by decide) (by decide) ready330 (by decide +kernel) (by decide +kernel)
private def r331 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31760462976⟩,⟨(0,6),30621849216⟩,⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),30742496016⟩,⟨(3,4),31764001296⟩,⟨(4,6),30656718096⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩,⟨(3,6),1985229328,3,6⟩],[⟨(0,3),(1,4),2,508224938880⟩,⟨(0,3),(3,6),1,30624093056⟩,⟨(1,4),(3,6),2,490589210640⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready331 : r331.valid (C28ChordBounds.chord 10141282173668590862783258296322)=true :=
  C28LongCover.complete r331 (C28ChordBounds.chord 10141282173668590862783258296322) (by decide +kernel) (C28LongCover.check_sound r331 (by decide +kernel))
theorem value331 : Target.{u} 7 10141282173668590862783258296322 10141436919715339448070809845986 :=
  C26LongNumeric.leaf r331 (by decide) (by decide) ready331 (by decide +kernel) (by decide +kernel)
private def r332 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993376⟩,⟨(1,6),31810994976⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030176⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128416⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,5),1985229088,2,5⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready332 : r332.valid (C28ChordBounds.chord 10141282173668590862233502482438)=true :=
  C28LongCover.complete r332 (C28ChordBounds.chord 10141282173668590862233502482438) (by decide +kernel) (C28LongCover.check_sound r332 (by decide +kernel))
theorem value332 : Target.{u} 7 10141282173668590862233502482438 10141436919715339448070809845990 :=
  C26LongNumeric.leaf r332 (by decide) (by decide) ready332 (by decide +kernel) (by decide +kernel)
private def r333 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩]⟩
private theorem ready333 : r333.valid (C28ChordBounds.chord 10141282173668590862233501958154)=true :=
  C28LongCover.complete r333 (C28ChordBounds.chord 10141282173668590862233501958154) (by decide +kernel) (C28LongCover.check_sound r333 (by decide +kernel))
theorem value333 : Target.{u} 7 10141282173668590862233501958154 10141436917354156206567262519530 :=
  C26LongNumeric.leaf r333 (by decide) (by decide) ready333 (by decide +kernel) (by decide +kernel)
private def r334 : Rule 7 := ⟨1,1985229328,5,484674,2,7,[⟨(2,4),31697699376⟩,⟨(2,5),31694804016⟩,⟨(2,6),31811912976⟩,⟨(2,7),32249239056⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(4,7),32285004336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready334 : r334.valid (C28ChordBounds.chord 10141282173668590862233506152458)=true :=
  C28LongCover.complete r334 (C28ChordBounds.chord 10141282173668590862233506152458) (by decide +kernel) (C28LongCover.check_sound r334 (by decide +kernel))
theorem value334 : Target.{u} 7 10141282173668590862233506152458 10141436917354156206567266713834 :=
  C26LongNumeric.leaf r334 (by decide) (by decide) ready334 (by decide +kernel) (by decide +kernel)
private def r335 : Rule 7 := ⟨1,1985229328,5,410128,0,6,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(0,6),31191029376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),31229219376⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(4,6),31814128176⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩]⟩
private theorem ready335 : r335.valid (C28ChordBounds.chord 10141282176029774103668324565002)=true :=
  C28LongCover.complete r335 (C28ChordBounds.chord 10141282176029774103668324565002) (by decide +kernel) (C28LongCover.check_sound r335 (by decide +kernel))
theorem value335 : Target.{u} 7 10141282176029774103668324565002 10141436919715339448002089320682 :=
  C26LongNumeric.leaf r335 (by decide) (by decide) ready335 (by decide +kernel) (by decide +kernel)
private def r336 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31760859936⟩,⟨(1,6),31810994976⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030176⟩,⟨(4,6),31814128176⟩],[]⟩
private theorem ready336 : r336.valid (C28ChordBounds.chord 10141282173668590862233501958158)=true :=
  C28LongCover.complete r336 (C28ChordBounds.chord 10141282173668590862233501958158) (by decide +kernel) (C28LongCover.check_sound r336 (by decide +kernel))
theorem value336 : Target.{u} 7 10141282173668590862233501958158 10141436919715339448002089320686 :=
  C26LongNumeric.leaf r336 (by decide) (by decide) ready336 (by decide +kernel) (by decide +kernel)
private def r337 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760613936⟩,⟨(2,5),31767802896⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,5),1985221168,3,5⟩,⟨(1,6),1985221168,3,6⟩],[⟨(1,5),(1,6),1,31827973168⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(3,5),(3,6),1,31830070288⟩]⟩]⟩
private theorem ready337 : r337.valid (C28ChordBounds.chord 10141282173668590862233503006730)=true :=
  C28LongCover.complete r337 (C28ChordBounds.chord 10141282173668590862233503006730) (by decide +kernel) (C28LongCover.check_sound r337 (by decide +kernel))
theorem value337 : Target.{u} 7 10141282173668590862233503006730 10141436919715339448002090369262 :=
  C26LongNumeric.leaf r337 (by decide) (by decide) ready337 (by decide +kernel) (by decide +kernel)
private def r338 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(1,6),31810994736⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31812896016⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready338 : r338.valid (C28ChordBounds.chord 10141282173668590862302221434890)=true :=
  C28LongCover.complete r338 (C28ChordBounds.chord 10141282173668590862302221434890) (by decide +kernel) (C28LongCover.check_sound r338 (by decide +kernel))
theorem value338 : Target.{u} 7 10141282173668590862302221434890 10141436919715339448070809845998 :=
  C26LongNumeric.leaf r338 (by decide) (by decide) ready338 (by decide +kernel) (by decide +kernel)
private def r339 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,3),31710331776⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,5),1982022928,0,2⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,5),(1,4),2,507398133120⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready339 : r339.valid (C28ChordBounds.chord 10141282173668590862508379865090)=true :=
  C28LongCover.complete r339 (C28ChordBounds.chord 10141282173668590862508379865090) (by decide +kernel) (C28LongCover.check_sound r339 (by decide +kernel))
theorem value339 : Target.{u} 7 10141282173668590862508379865090 10141436919715339447795931414758 :=
  C26LongNumeric.leaf r339 (by decide) (by decide) ready339 (by decide +kernel) (by decide +kernel)
private def r340 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),30707824656⟩,⟨(1,5),31712368656⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),30710908176⟩,⟨(4,5),31767933456⟩,⟨(4,6),30656718096⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready340 : r340.valid (C28ChordBounds.chord 10141282173668590863058135678978)=true :=
  C28LongCover.complete r340 (C28ChordBounds.chord 10141282173668590863058135678978) (by decide +kernel) (C28LongCover.check_sound r340 (by decide +kernel))
theorem value340 : Target.{u} 7 10141282173668590863058135678978 10141436919715339448345687228646 :=
  C26LongNumeric.leaf r340 (by decide) (by decide) ready340 (by decide +kernel) (by decide +kernel)
private def r341 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,3),31710331776⟩,⟨(0,4),31760462976⟩,⟨(0,5),31710201216⟩,⟨(1,2),31763671056⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31717671696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(3,5),2,507403126800⟩]⟩]⟩
private theorem ready341 : r341.valid (C28ChordBounds.chord 10141282173668590862508380389378)=true :=
  C28LongCover.complete r341 (C28ChordBounds.chord 10141282173668590862508380389378) (by decide +kernel) (C28LongCover.check_sound r341 (by decide +kernel))
theorem value341 : Target.{u} 7 10141282173668590862508380389378 10141436919715339448345687752934 :=
  C26LongNumeric.leaf r341 (by decide) (by decide) ready341 (by decide +kernel) (by decide +kernel)
private def r342 : Rule 7 := ⟨1,1985229328,7,124076833,1,7,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31712368656⟩,⟨(1,7),32231543856⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(4,7),32282666256⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,5),2,507499526160⟩]⟩,⟨[⟨(1,6),1981895728,4,6⟩,⟨(2,7),1982022928,5,7⟩],[⟨(1,6),(2,7),2,520282794000⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(3,6),(5,7),2,521104024080⟩]⟩]⟩
private theorem ready342 : r342.valid (C28ChordBounds.chord 10141282173668590862508379865098)=true :=
  C28LongCover.complete r342 (C28ChordBounds.chord 10141282173668590862508379865098) (by decide +kernel) (C28LongCover.check_sound r342 (by decide +kernel))
theorem value342 : Target.{u} 7 10141282173668590862508379865098 10141436919715339448345687752942 :=
  C26LongNumeric.leaf r342 (by decide) (by decide) ready342 (by decide +kernel) (by decide +kernel)
private def r343 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready343 : r343.valid (C28ChordBounds.chord 10141282173668590862233499861010)=true :=
  C28LongCover.complete r343 (C28ChordBounds.chord 10141282173668590862233499861010) (by decide +kernel) (C28LongCover.check_sound r343 (by decide +kernel))
theorem value343 : Target.{u} 7 10141282173668590862233499861010 10141436919715294411868374040830 :=
  C26LongNumeric.leaf r343 (by decide) (by decide) ready343 (by decide +kernel) (by decide +kernel)
private def r344 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(1,4),1,31712614720⟩,⟨(1,3),(2,5),2,507499526160⟩,⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready344 : r344.valid (C28ChordBounds.chord 10141282173668590862508377767954)=true :=
  C28LongCover.complete r344 (C28ChordBounds.chord 10141282173668590862508377767954) (by decide +kernel) (C28LongCover.check_sound r344 (by decide +kernel))
theorem value344 : Target.{u} 7 10141282173668590862508377767954 10141436919715294412143251947774 :=
  C26LongNumeric.leaf r344 (by decide) (by decide) ready344 (by decide +kernel) (by decide +kernel)
private def r345 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31762552896⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,5),2,508301509440⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready345 : r345.valid (C28ChordBounds.chord 10141282173668599869432754602002)=true :=
  C28LongCover.complete r345 (C28ChordBounds.chord 10141282173668599869432754602002) (by decide +kernel) (C28LongCover.check_sound r345 (by decide +kernel))
theorem value345 : Target.{u} 7 10141282173668599869432754602002 10141436919715303419342506688766 :=
  C26LongNumeric.leaf r345 (by decide) (by decide) ready345 (by decide +kernel) (by decide +kernel)
private def r346 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767863616⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready346 : r346.valid (C28ChordBounds.chord 10141282173668590862233500909586)=true :=
  C28LongCover.complete r346 (C28ChordBounds.chord 10141282173668590862233500909586) (by decide +kernel) (C28LongCover.check_sound r346 (by decide +kernel))
theorem value346 : Target.{u} 7 10141282173668590862233500909586 10141436919715294412143252996350 :=
  C26LongNumeric.leaf r346 (by decide) (by decide) ready346 (by decide +kernel) (by decide +kernel)
private def r347 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31762552896⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767863616⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready347 : r347.valid (C28ChordBounds.chord 10141282173668599869432755650578)=true :=
  C28LongCover.complete r347 (C28ChordBounds.chord 10141282173668599869432755650578) (by decide +kernel) (C28LongCover.check_sound r347 (by decide +kernel))
theorem value347 : Target.{u} 7 10141282173668599869432755650578 10141436919715303419342507737342 :=
  C26LongNumeric.leaf r347 (by decide) (by decide) ready347 (by decide +kernel) (by decide +kernel)
private def r348 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready348 : r348.valid (C28ChordBounds.chord 10141282173668590862370938814482)=true :=
  C28LongCover.complete r348 (C28ChordBounds.chord 10141282173668590862370938814482) (by decide +kernel) (C28LongCover.check_sound r348 (by decide +kernel))
theorem value348 : Target.{u} 7 10141282173668590862370938814482 10141436919715303419479941447926 :=
  C26LongNumeric.leaf r348 (by decide) (by decide) ready348 (by decide +kernel) (by decide +kernel)
private def r349 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810802736⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready349 : r349.valid (C28ChordBounds.chord 10141282173668590862370938814490)=true :=
  C28LongCover.complete r349 (C28ChordBounds.chord 10141282173668590862370938814490) (by decide +kernel) (C28LongCover.check_sound r349 (by decide +kernel))
theorem value349 : Target.{u} 7 10141282173668590862370938814490 10141436919715303419479941447934 :=
  C26LongNumeric.leaf r349 (by decide) (by decide) ready349 (by decide +kernel) (by decide +kernel)
private def r350 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31761596736⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767863616⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready350 : r350.valid (C28ChordBounds.chord 10141282173668590862370939863058)=true :=
  C28LongCover.complete r350 (C28ChordBounds.chord 10141282173668590862370939863058) (by decide +kernel) (C28LongCover.check_sound r350 (by decide +kernel))
theorem value350 : Target.{u} 7 10141282173668590862370939863058 10141436919715303419479942496510 :=
  C26LongNumeric.leaf r350 (by decide) (by decide) ready350 (by decide +kernel) (by decide +kernel)
private def r351 : Rule 7 := ⟨1,1985229328,5,480305,1,7,[⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,7),32235660096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694619456⟩,⟨(3,7),32264774976⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282662416⟩,⟨(5,7),32302506816⟩],[]⟩
private theorem ready351 : r351.valid (C28ChordBounds.chord 10141282173668590862370943008786)=true :=
  C28LongCover.complete r351 (C28ChordBounds.chord 10141282173668590862370943008786) (by decide +kernel) (C28LongCover.check_sound r351 (by decide +kernel))
theorem value351 : Target.{u} 7 10141282173668590862370943008786 10141436919715303419479946690814 :=
  C26LongNumeric.leaf r351 (by decide) (by decide) ready351 (by decide +kernel) (by decide +kernel)
private def r352 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(3,5),2,508302596160⟩]⟩]⟩
private theorem ready352 : r352.valid (C28ChordBounds.chord 10141282173668590862233500385298)=true :=
  C28LongCover.complete r352 (C28ChordBounds.chord 10141282173668590862233500385298) (by decide +kernel) (C28LongCover.check_sound r352 (by decide +kernel))
theorem value352 : Target.{u} 7 10141282173668590862233500385298 10141436919715294412143249326330 :=
  C26LongNumeric.leaf r352 (by decide) (by decide) ready352 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long7
