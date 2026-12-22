module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r372 : Rule 7 := ⟨1,1985229328,6,7754802,2,7,[⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31812896016⟩,⟨(3,7),32264967696⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(4,6),2,509292479760⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready372 : r372.valid (C28ChordBounds.chord 10141282173668590862302225629186)=true :=
  C28LongCover.complete r372 (C28ChordBounds.chord 10141282173668590862302225629186) (by decide +kernel) (C28LongCover.check_sound r372 (by decide +kernel))
theorem value372 : Target.{u} 7 10141282173668590862302225629186 10141436919715303419273790357734 :=
  C28LongNumeric.leaf r372 (by decide) (by decide) ready372 (by decide +kernel) (by decide +kernel)
private def r373 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),31760466816⟩,⟨(0,4),31760462976⟩,⟨(0,6),30939371136⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31010931216⟩,⟨(4,6),30908376336⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,2),(1,4),2,508174807680⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready373 : r373.valid (C28ChordBounds.chord 10141282173668626891099240398850)=true :=
  C28LongCover.complete r373 (C28ChordBounds.chord 10141282173668626891099240398850) (by decide +kernel) (C28LongCover.check_sound r373 (by decide +kernel))
theorem value373 : Target.{u} 7 10141282173668626891099240398850 10141436919715339448070809321702 :=
  C28LongNumeric.leaf r373 (by decide) (by decide) ready373 (by decide +kernel) (by decide +kernel)
private def r374 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready374 : r374.valid (C28ChordBounds.chord 10141282173668590862233502482434)=true :=
  C28LongCover.complete r374 (C28ChordBounds.chord 10141282173668590862233502482434) (by decide +kernel) (C28LongCover.check_sound r374 (by decide +kernel))
theorem value374 : Target.{u} 7 10141282173668590862233502482434 10141436917354156206567267762402 :=
  C28LongNumeric.leaf r374 (by decide) (by decide) ready374 (by decide +kernel) (by decide +kernel)
private def r375 : Rule 7 := ⟨1,1985229328,5,410400,0,6,[⟨(0,2),31763665536⟩,⟨(0,4),31760462976⟩,⟨(0,6),31191029376⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31229223696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),2,509294486400⟩]⟩]⟩
private theorem ready375 : r375.valid (C28ChordBounds.chord 10141282176029774103668325089282)=true :=
  C28LongCover.complete r375 (C28ChordBounds.chord 10141282176029774103668325089282) (by decide +kernel) (C28LongCover.check_sound r375 (by decide +kernel))
theorem value375 : Target.{u} 7 10141282176029774103668325089282 10141436919715339448002090369250 :=
  C28LongNumeric.leaf r375 (by decide) (by decide) ready375 (by decide +kernel) (by decide +kernel)
private def r376 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,3),31763600256⟩,⟨(0,4),31760524416⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready376 : r376.valid (C28ChordBounds.chord 10141282173668590862302221959170)=true :=
  C28LongCover.complete r376 (C28ChordBounds.chord 10141282173668590862302221959170) (by decide +kernel) (C28LongCover.check_sound r376 (by decide +kernel))
theorem value376 : Target.{u} 7 10141282173668590862302221959170 10141436919715339448070809845986 :=
  C28LongNumeric.leaf r376 (by decide) (by decide) ready376 (by decide +kernel) (by decide +kernel)
private def r377 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993376⟩,⟨(1,6),31810994976⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030176⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128416⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,5),1985229088,2,5⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready377 : r377.valid (C28ChordBounds.chord 10141282173668590862233502482438)=true :=
  C28LongCover.complete r377 (C28ChordBounds.chord 10141282173668590862233502482438) (by decide +kernel) (C28LongCover.check_sound r377 (by decide +kernel))
theorem value377 : Target.{u} 7 10141282173668590862233502482438 10141436919715339448070809845990 :=
  C28LongNumeric.leaf r377 (by decide) (by decide) ready377 (by decide +kernel) (by decide +kernel)
private def r378 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩]⟩
private theorem ready378 : r378.valid (C28ChordBounds.chord 10141282173668590862233501958154)=true :=
  C28LongCover.complete r378 (C28ChordBounds.chord 10141282173668590862233501958154) (by decide +kernel) (C28LongCover.check_sound r378 (by decide +kernel))
theorem value378 : Target.{u} 7 10141282173668590862233501958154 10141436917354156206635985666282 :=
  C28LongNumeric.leaf r378 (by decide) (by decide) ready378 (by decide +kernel) (by decide +kernel)
private def r379 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready379 : r379.valid (C28ChordBounds.chord 10141282173668590862233502482442)=true :=
  C28LongCover.complete r379 (C28ChordBounds.chord 10141282173668590862233502482442) (by decide +kernel) (C28LongCover.check_sound r379 (by decide +kernel))
theorem value379 : Target.{u} 7 10141282173668590862233502482442 10141436917354156206086226182378 :=
  C28LongNumeric.leaf r379 (by decide) (by decide) ready379 (by decide +kernel) (by decide +kernel)
private def r380 : Rule 7 := ⟨1,1985229328,5,484674,2,7,[⟨(2,4),31763997456⟩,⟨(2,5),31694804016⟩,⟨(2,6),31811912976⟩,⟨(2,7),32249239056⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(4,7),32285004336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready380 : r380.valid (C28ChordBounds.chord 10141282173668590862233506676746)=true :=
  C28LongCover.complete r380 (C28ChordBounds.chord 10141282173668590862233506676746) (by decide +kernel) (C28LongCover.check_sound r380 (by decide +kernel))
theorem value380 : Target.{u} 7 10141282173668590862233506676746 10141436917354156206086230376682 :=
  C28LongNumeric.leaf r380 (by decide) (by decide) ready380 (by decide +kernel) (by decide +kernel)
private def r381 : Rule 7 := ⟨1,1985229328,5,410128,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31760462976⟩,⟨(0,6),30621849216⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,4),31763997456⟩,⟨(2,6),30742496016⟩,⟨(4,6),30656718096⟩],[]⟩
private theorem ready381 : r381.valid (C28ChordBounds.chord 10141282173668590862783258296330)=true :=
  C28LongCover.complete r381 (C28ChordBounds.chord 10141282173668590862783258296330) (by decide +kernel) (C28LongCover.check_sound r381 (by decide +kernel))
theorem value381 : Target.{u} 7 10141282173668590862783258296330 10141436917354156206635986190570 :=
  C28LongNumeric.leaf r381 (by decide) (by decide) ready381 (by decide +kernel) (by decide +kernel)
private def r382 : Rule 7 := ⟨1,1985229328,5,410128,0,6,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(0,6),31191029376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),31229219376⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(4,6),31814128176⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩]⟩
private theorem ready382 : r382.valid (C28ChordBounds.chord 10141282176029774103668324565002)=true :=
  C28LongCover.complete r382 (C28ChordBounds.chord 10141282176029774103668324565002) (by decide +kernel) (C28LongCover.check_sound r382 (by decide +kernel))
theorem value382 : Target.{u} 7 10141282176029774103668324565002 10141436919715339448070808797418 :=
  C28LongNumeric.leaf r382 (by decide) (by decide) ready382 (by decide +kernel) (by decide +kernel)
private def r383 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31760859936⟩,⟨(1,6),31810994976⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030176⟩,⟨(4,6),31814128176⟩],[]⟩
private theorem ready383 : r383.valid (C28ChordBounds.chord 10141282173668590862233501958158)=true :=
  C28LongCover.complete r383 (C28ChordBounds.chord 10141282173668590862233501958158) (by decide +kernel) (C28LongCover.check_sound r383 (by decide +kernel))
theorem value383 : Target.{u} 7 10141282173668590862233501958158 10141436919715339448070808797422 :=
  C28LongNumeric.leaf r383 (by decide) (by decide) ready383 (by decide +kernel) (by decide +kernel)
private def r384 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760613936⟩,⟨(2,5),31767802896⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,5),1985221168,3,5⟩,⟨(1,6),1985221168,3,6⟩],[⟨(1,5),(1,6),1,31827973168⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(3,5),(3,6),1,31830070288⟩]⟩]⟩
private theorem ready384 : r384.valid (C28ChordBounds.chord 10141282173668590862233503006730)=true :=
  C28LongCover.complete r384 (C28ChordBounds.chord 10141282173668590862233503006730) (by decide +kernel) (C28LongCover.check_sound r384 (by decide +kernel))
theorem value384 : Target.{u} 7 10141282173668590862233503006730 10141436919715339448070809845998 :=
  C28LongNumeric.leaf r384 (by decide) (by decide) ready384 (by decide +kernel) (by decide +kernel)
private def r385 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,3),31710331776⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,5),1982022928,0,2⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,5),(1,4),2,507398133120⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready385 : r385.valid (C28ChordBounds.chord 10141282173668590862508379865090)=true :=
  C28LongCover.complete r385 (C28ChordBounds.chord 10141282173668590862508379865090) (by decide +kernel) (C28LongCover.check_sound r385 (by decide +kernel))
theorem value385 : Target.{u} 7 10141282173668590862508379865090 10141436919715303419548668788974 :=
  C28LongNumeric.leaf r385 (by decide) (by decide) ready385 (by decide +kernel) (by decide +kernel)
private def r386 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),31710331776⟩,⟨(0,4),31760462976⟩,⟨(0,6),30942504576⟩,⟨(1,2),31763671056⟩,⟨(1,4),30910269456⟩,⟨(2,3),31763694096⟩,⟨(2,4),30945731856⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,6),30910465296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(1,6),1933926928,1,3⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready386 : r386.valid (C28ChordBounds.chord 10141282173668626891305398829058)=true :=
  C28LongCover.complete r386 (C28ChordBounds.chord 10141282173668626891305398829058) (by decide +kernel) (C28LongCover.check_sound r386 (by decide +kernel))
theorem value386 : Target.{u} 7 10141282173668626891305398829058 10141436919715339448345687752942 :=
  C28LongNumeric.leaf r386 (by decide) (by decide) ready386 (by decide +kernel) (by decide +kernel)
private def r387 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready387 : r387.valid (C28ChordBounds.chord 10141282173668590862233499861010)=true :=
  C28LongCover.complete r387 (C28ChordBounds.chord 10141282173668590862233499861010) (by decide +kernel) (C28LongCover.check_sound r387 (by decide +kernel))
theorem value387 : Target.{u} 7 10141282173668590862233499861010 10141436919715294412143248802042 :=
  C28LongNumeric.leaf r387 (by decide) (by decide) ready387 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
