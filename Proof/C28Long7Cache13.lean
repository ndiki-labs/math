module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r388 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31762552896⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,5),2,508301509440⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready388 : r388.valid (C28ChordBounds.chord 10141282173668599869432754602002)=true :=
  C28LongCover.complete r388 (C28ChordBounds.chord 10141282173668599869432754602002) (by decide +kernel) (C28LongCover.check_sound r388 (by decide +kernel))
theorem value388 : Target.{u} 7 10141282173668599869432754602002 10141436919715303419342503543034 :=
  C28LongNumeric.leaf r388 (by decide) (by decide) ready388 (by decide +kernel) (by decide +kernel)
private def r389 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready389 : r389.valid (C28ChordBounds.chord 10141282173668590862233499861014)=true :=
  C28LongCover.complete r389 (C28ChordBounds.chord 10141282173668590862233499861014) (by decide +kernel) (C28LongCover.check_sound r389 (by decide +kernel))
theorem value389 : Target.{u} 7 10141282173668590862233499861014 10141436919715303419342503543038 :=
  C28LongNumeric.leaf r389 (by decide) (by decide) ready389 (by decide +kernel) (by decide +kernel)
private def r390 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694488896⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩]⟩
private theorem ready390 : r390.valid (C28ChordBounds.chord 10141282173668590862233504055314)=true :=
  C28LongCover.complete r390 (C28ChordBounds.chord 10141282173668590862233504055314) (by decide +kernel) (C28LongCover.check_sound r390 (by decide +kernel))
theorem value390 : Target.{u} 7 10141282173668590862233504055314 10141436919715303419342507737338 :=
  C28LongNumeric.leaf r390 (by decide) (by decide) ready390 (by decide +kernel) (by decide +kernel)
private def r391 : Rule 7 := ⟨1,1985229328,5,480033,1,7,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31700894496⟩,⟨(1,7),32235668256⟩,⟨(2,3),31763694096⟩,⟨(2,7),32249239056⟩,⟨(3,5),31694488896⟩,⟨(3,7),32267133216⟩,⟨(5,7),32302506816⟩],[⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready391 : r391.valid (C28ChordBounds.chord 10141282173668590862233504055318)=true :=
  C28LongCover.complete r391 (C28ChordBounds.chord 10141282173668590862233504055318) (by decide +kernel) (C28LongCover.check_sound r391 (by decide +kernel))
theorem value391 : Target.{u} 7 10141282173668590862233504055318 10141436919715303419342507737342 :=
  C28LongNumeric.leaf r391 (by decide) (by decide) ready391 (by decide +kernel) (by decide +kernel)
private def r392 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready392 : r392.valid (C28ChordBounds.chord 10141282173668590862370938814482)=true :=
  C28LongCover.complete r392 (C28ChordBounds.chord 10141282173668590862370938814482) (by decide +kernel) (C28LongCover.check_sound r392 (by decide +kernel))
theorem value392 : Target.{u} 7 10141282173668590862370938814482 10141436919715303418930186682614 :=
  C28LongNumeric.leaf r392 (by decide) (by decide) ready392 (by decide +kernel) (by decide +kernel)
private def r393 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready393 : r393.valid (C28ChordBounds.chord 10141282173668590862920694628370)=true :=
  C28LongCover.complete r393 (C28ChordBounds.chord 10141282173668590862920694628370) (by decide +kernel) (C28LongCover.check_sound r393 (by decide +kernel))
theorem value393 : Target.{u} 7 10141282173668590862920694628370 10141436919715303419479942496502 :=
  C28LongNumeric.leaf r393 (by decide) (by decide) ready393 (by decide +kernel) (by decide +kernel)
private def r394 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810802736⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready394 : r394.valid (C28ChordBounds.chord 10141282173668590862370938814490)=true :=
  C28LongCover.complete r394 (C28ChordBounds.chord 10141282173668590862370938814490) (by decide +kernel) (C28LongCover.check_sound r394 (by decide +kernel))
theorem value394 : Target.{u} 7 10141282173668590862370938814490 10141436919715303419479942496510 :=
  C28LongNumeric.leaf r394 (by decide) (by decide) ready394 (by decide +kernel) (by decide +kernel)
private def r395 : Rule 7 := ⟨1,1985229328,5,480305,1,7,[⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,7),32235660096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694619456⟩,⟨(3,7),32264774976⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282662416⟩,⟨(5,7),32302506816⟩],[]⟩
private theorem ready395 : r395.valid (C28ChordBounds.chord 10141282173668590862370943008786)=true :=
  C28LongCover.complete r395 (C28ChordBounds.chord 10141282173668590862370943008786) (by decide +kernel) (C28LongCover.check_sound r395 (by decide +kernel))
theorem value395 : Target.{u} 7 10141282173668590862370943008786 10141436919715303419479946690814 :=
  C28LongNumeric.leaf r395 (by decide) (by decide) ready395 (by decide +kernel) (by decide +kernel)
private def r396 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(3,5),2,508302596160⟩]⟩]⟩
private theorem ready396 : r396.valid (C28ChordBounds.chord 10141282173668590862233500385298)=true :=
  C28LongCover.complete r396 (C28ChordBounds.chord 10141282173668590862233500385298) (by decide +kernel) (C28LongCover.check_sound r396 (by decide +kernel))
theorem value396 : Target.{u} 7 10141282173668590862233500385298 10141436919715303419067621966046 :=
  C28LongNumeric.leaf r396 (by decide) (by decide) ready396 (by decide +kernel) (by decide +kernel)
private def r397 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(2,6),30386185536⟩,⟨(3,4),31764001296⟩,⟨(3,6),30370456896⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready397 : r397.valid (C28ChordBounds.chord 10141282173668590862233508773906)=true :=
  C28LongCover.complete r397 (C28ChordBounds.chord 10141282173668590862233508773906) (by decide +kernel) (C28LongCover.check_sound r397 (by decide +kernel))
theorem value397 : Target.{u} 7 10141282173668590862233508773906 10141436919715303419067630354654 :=
  C28LongNumeric.leaf r397 (by decide) (by decide) ready397 (by decide +kernel) (by decide +kernel)
private def r398 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(2,6),31811777616⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(3,5),2,508302596160⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready398 : r398.valid (C28ChordBounds.chord 10141282173668590862233500385330)=true :=
  C28LongCover.complete r398 (C28ChordBounds.chord 10141282173668590862233500385330) (by decide +kernel) (C28LongCover.check_sound r398 (by decide +kernel))
theorem value398 : Target.{u} 7 10141282173668590862233500385330 10141436919715303419067630354686 :=
  C28LongNumeric.leaf r398 (by decide) (by decide) ready398 (by decide +kernel) (by decide +kernel)
private def r399 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31717671696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31710217536⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(1,3),(1,4),1,31712614720⟩]⟩]⟩
private theorem ready399 : r399.valid (C28ChordBounds.chord 10141282173668590862508378292242)=true :=
  C28LongCover.complete r399 (C28ChordBounds.chord 10141282173668590862508378292242) (by decide +kernel) (C28LongCover.check_sound r399 (by decide +kernel))
theorem value399 : Target.{u} 7 10141282173668590862508378292242 10141436919715303419342508261630 :=
  C28LongNumeric.leaf r399 (by decide) (by decide) ready399 (by decide +kernel) (by decide +kernel)
private def r400 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810856256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(2,6),31812043536⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814132496⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready400 : r400.valid (C28ChordBounds.chord 10141282173668590862370939338770)=true :=
  C28LongCover.complete r400 (C28ChordBounds.chord 10141282173668590862370939338770) (by decide +kernel) (C28LongCover.check_sound r400 (by decide +kernel))
theorem value400 : Target.{u} 7 10141282173668590862370939338770 10141436919715303419479947215102 :=
  C28LongNumeric.leaf r400 (by decide) (by decide) ready400 (by decide +kernel) (by decide +kernel)
private def r401 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready401 : r401.valid (C28ChordBounds.chord 10141282173668590862302219337746)=true :=
  C28LongCover.complete r401 (C28ChordBounds.chord 10141282173668590862302219337746) (by decide +kernel) (C28LongCover.check_sound r401 (by decide +kernel))
theorem value401 : Target.{u} 7 10141282173668590862302219337746 10141282177210374732478355341558 :=
  C28LongNumeric.leaf r401 (by decide) (by decide) ready401 (by decide +kernel) (by decide +kernel)
private def r402 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready402 : r402.valid (C28ChordBounds.chord 10141282173668590862439658291218)=true :=
  C28LongCover.complete r402 (C28ChordBounds.chord 10141282173668590862439658291218) (by decide +kernel) (C28LongCover.check_sound r402 (by decide +kernel))
theorem value402 : Target.{u} 7 10141282173668590862439658291218 10141282177210374732615793246454 :=
  C28LongNumeric.leaf r402 (by decide) (by decide) ready402 (by decide +kernel) (by decide +kernel)
private def r403 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready403 : r403.valid (C28ChordBounds.chord 10141282173668590862439659339794)=true :=
  C28LongCover.complete r403 (C28ChordBounds.chord 10141282173668590862439659339794) (by decide +kernel) (C28LongCover.check_sound r403 (by decide +kernel))
theorem value403 : Target.{u} 7 10141282173668590862439659339794 10141282177210374732615794295030 :=
  C28LongNumeric.leaf r403 (by decide) (by decide) ready403 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
