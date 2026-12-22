module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private paid profile certificate for the half-length 43. -/
namespace Erdos556External.EvenPaidProfileData43

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenPaidNumerics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<171 then
    if s<85 then
      if s<42 then
        if s<21 then
          if s<10 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<7 then
                10+5*(s-5)
              else
                if s<8 then
                  21
                else
                  28+8*(s-8)
          else
            if s<15 then
              if s<12 then
                45+10*(s-10)
              else
                if s<13 then
                  66
                else
                  78+13*(s-13)
            else
              if s<18 then
                if s<16 then
                  105
                else
                  120+16*(s-16)
              else
                if s<19 then
                  153
                else
                  171+19*(s-19)
        else
          if s<31 then
            if s<26 then
              if s<23 then
                210+21*(s-21)
              else
                if s<24 then
                  253
                else
                  276+24*(s-24)
            else
              if s<28 then
                325+26*(s-26)
              else
                if s<29 then
                  378
                else
                  406+29*(s-29)
          else
            if s<36 then
              if s<33 then
                465+31*(s-31)
              else
                if s<34 then
                  528
                else
                  561+34*(s-34)
            else
              if s<39 then
                if s<37 then
                  630
                else
                  666+37*(s-37)
              else
                if s<40 then
                  741
                else
                  780+40*(s-40)
      else
        if s<63 then
          if s<52 then
            if s<47 then
              if s<44 then
                861+42*(s-42)
              else
                if s<45 then
                  946
                else
                  990+45*(s-45)
            else
              if s<49 then
                1081+47*(s-47)
              else
                if s<50 then
                  1176
                else
                  1225+50*(s-50)
          else
            if s<57 then
              if s<54 then
                1326+52*(s-52)
              else
                if s<55 then
                  1431
                else
                  1485+55*(s-55)
            else
              if s<60 then
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
              else
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
        else
          if s<74 then
            if s<68 then
              if s<65 then
                1953+63*(s-63)
              else
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
            else
              if s<71 then
                if s<69 then
                  2278
                else
                  2346+69*(s-69)
              else
                if s<72 then
                  2485
                else
                  2556+72*(s-72)
          else
            if s<79 then
              if s<76 then
                2701+74*(s-74)
              else
                if s<77 then
                  2850
                else
                  2926+77*(s-77)
            else
              if s<82 then
                if s<80 then
                  3081
                else
                  3160+80*(s-80)
              else
                if s<83 then
                  3321
                else
                  3403+83*(s-83)
    else
      if s<128 then
        if s<106 then
          if s<95 then
            if s<90 then
              if s<87 then
                3570+1*(s-85)
              else
                if s<88 then
                  3573
                else
                  3576+4*(s-88)
            else
              if s<92 then
                3585+6*(s-90)
              else
                if s<93 then
                  3598
                else
                  3606+9*(s-93)
          else
            if s<100 then
              if s<97 then
                3625+11*(s-95)
              else
                if s<98 then
                  3648
                else
                  3661+14*(s-98)
            else
              if s<103 then
                if s<101 then
                  3690
                else
                  3706+17*(s-101)
              else
                if s<104 then
                  3741
                else
                  3760+20*(s-104)
        else
          if s<117 then
            if s<111 then
              if s<108 then
                3801+22*(s-106)
              else
                if s<109 then
                  3846
                else
                  3870+25*(s-109)
            else
              if s<114 then
                if s<112 then
                  3921
                else
                  3948+28*(s-112)
              else
                if s<115 then
                  4005
                else
                  4035+31*(s-115)
          else
            if s<122 then
              if s<119 then
                4098+33*(s-117)
              else
                if s<120 then
                  4165
                else
                  4200+36*(s-120)
            else
              if s<125 then
                if s<123 then
                  4273
                else
                  4311+39*(s-123)
              else
                if s<126 then
                  4390
                else
                  4431+42*(s-126)
      else
        if s<149 then
          if s<138 then
            if s<133 then
              if s<130 then
                4516+44*(s-128)
              else
                if s<131 then
                  4605
                else
                  4651+47*(s-131)
            else
              if s<135 then
                4746+49*(s-133)
              else
                if s<136 then
                  4845
                else
                  4896+52*(s-136)
          else
            if s<143 then
              if s<140 then
                5001+54*(s-138)
              else
                if s<141 then
                  5110
                else
                  5166+57*(s-141)
            else
              if s<146 then
                if s<144 then
                  5281
                else
                  5340+60*(s-144)
              else
                if s<147 then
                  5461
                else
                  5523+63*(s-147)
        else
          if s<160 then
            if s<154 then
              if s<151 then
                5650+65*(s-149)
              else
                if s<152 then
                  5781
                else
                  5848+68*(s-152)
            else
              if s<157 then
                if s<155 then
                  5985
                else
                  6055+71*(s-155)
              else
                if s<158 then
                  6198
                else
                  6271+74*(s-158)
          else
            if s<165 then
              if s<162 then
                6420+76*(s-160)
              else
                if s<163 then
                  6573
                else
                  6651+79*(s-163)
            else
              if s<168 then
                if s<166 then
                  6810
                else
                  6891+82*(s-166)
              else
                if s<169 then
                  7056
                else
                  7140+85*(s-169)
  else
    if s<256 then
      if s<213 then
        if s<192 then
          if s<181 then
            if s<176 then
              if s<173 then
                7403+48*(s-171)
              else
                7500+49*(s-173)
            else
              7647+50*(s-176)
          else
            if s<186 then
              if s<183 then
                7898+51*(s-181)
              else
                if s<184 then
                  8000
                else
                  8051+52*(s-184)
            else
              if s<189 then
                8155+52*(s-186)
              else
                8312+53*(s-189)
        else
          if s<202 then
            if s<197 then
              8471+54*(s-192)
            else
              if s<199 then
                8742+55*(s-197)
              else
                if s<200 then
                  8852
                else
                  8907+56*(s-200)
          else
            if s<207 then
              if s<204 then
                9019+56*(s-202)
              else
                9131+57*(s-204)
            else
              if s<210 then
                if s<208 then
                  9302
                else
                  9359+58*(s-208)
              else
                9475+58*(s-210)
      else
        if s<234 then
          if s<223 then
            if s<218 then
              if s<215 then
                9650+59*(s-213)
              else
                if s<216 then
                  9768
                else
                  9827+60*(s-216)
            else
              if s<220 then
                9947+60*(s-218)
              else
                10067+61*(s-220)
          else
            if s<228 then
              if s<225 then
                10250+61*(s-223)
              else
                10373+62*(s-225)
            else
              if s<231 then
                10559+63*(s-228)
              else
                if s<232 then
                  10748
                else
                  10811+64*(s-232)
        else
          if s<245 then
            if s<239 then
              if s<236 then
                10939+64*(s-234)
              else
                11067+65*(s-236)
            else
              if s<242 then
                if s<240 then
                  11262
                else
                  11327+66*(s-240)
              else
                11459+66*(s-242)
          else
            if s<250 then
              if s<247 then
                11658+67*(s-245)
              else
                if s<248 then
                  11792
                else
                  11859+68*(s-248)
            else
              if s<253 then
                11995+68*(s-250)
              else
                12200+69*(s-253)
    else
      if s<299 then
        if s<277 then
          if s<266 then
            if s<261 then
              12407+70*(s-256)
            else
              if s<263 then
                12758+71*(s-261)
              else
                if s<264 then
                  12900
                else
                  12971+72*(s-264)
          else
            if s<271 then
              if s<268 then
                13115+72*(s-266)
              else
                13259+73*(s-268)
            else
              if s<274 then
                if s<272 then
                  13478
                else
                  13551+74*(s-272)
              else
                13699+74*(s-274)
        else
          if s<288 then
            if s<282 then
              if s<279 then
                13922+75*(s-277)
              else
                if s<280 then
                  14072
                else
                  14147+76*(s-280)
            else
              if s<285 then
                14299+76*(s-282)
              else
                14528+77*(s-285)
          else
            if s<293 then
              14759+78*(s-288)
            else
              if s<296 then
                15150+79*(s-293)
              else
                15387+80*(s-296)
      else
        if s<320 then
          if s<309 then
            if s<304 then
              if s<301 then
                15627+80*(s-299)
              else
                15788+81*(s-301)
            else
              16031+82*(s-304)
          else
            if s<314 then
              if s<311 then
                16442+83*(s-309)
              else
                if s<312 then
                  16608
                else
                  16691+84*(s-312)
            else
              if s<317 then
                16859+84*(s-314)
              else
                17112+85*(s-317)
        else
          if s<331 then
            if s<325 then
              17367+86*(s-320)
            else
              if s<328 then
                17798+87*(s-325)
              else
                18059+88*(s-328)
          else
            if s<336 then
              if s<333 then
                18323+88*(s-331)
              else
                18500+89*(s-333)
            else
              if s<339 then
                18767+90*(s-336)
              else
                if s<340 then
                  19037
                else
                  19127+91*(s-340)

private theorem slice_0 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 39=true := by decide +kernel

private theorem slice_40 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 40=true := by decide +kernel

private theorem slice_41 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 41=true := by decide +kernel

private theorem slice_42 :
    FiniteBooleanRows.slice 342 8 (row 43 values) 42=true := by decide +kernel

private theorem rows : (List.range (order 43+1)).all (row 43 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<43 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨
    i=41 ∨ i=42 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40
  · exact slice_41
  · exact slice_42

theorem profile : Nonempty (Profile 43) :=
  profile_from_rows 43 (by decide) values rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenPaidProfileData43
