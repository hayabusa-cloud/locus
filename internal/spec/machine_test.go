// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package spec_test

import (
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/locus/internal/spec"
)

func TestPublicationSchedules(t *testing.T) {
	for _, unsafeFinalize := range []bool{true, false} {
		report, err := spec.ExplorePublication(3000000, unsafeFinalize)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("unsafeFinalize=%v states=%d transitions=%d", unsafeFinalize, report.States, report.Transitions)
		if unsafeFinalize {
			if len(report.Counterexample) == 0 {
				t.Fatal("rejected finalization design lost its counterexample")
			}
			t.Log(strings.Join(report.Counterexample, "\n"))
		} else if len(report.Counterexample) != 0 {
			t.Fatal(strings.Join(report.Counterexample, "\n"))
		}
		short, err := spec.ExplorePublication(report.States-1, unsafeFinalize)
		if err == nil || short.States != report.States-1 || len(short.Counterexample) != 0 {
			t.Fatalf("one state short: got %d states, %d trace entries, %v", short.States, len(short.Counterexample), err)
		}
		exact, err := spec.ExplorePublication(report.States, unsafeFinalize)
		if err != nil || exact.States != report.States || exact.Transitions != report.Transitions || !slices.Equal(exact.Counterexample, report.Counterexample) {
			t.Fatalf("exact limit: got %d states, %d transitions, %v", exact.States, exact.Transitions, err)
		}
	}
}

func TestPublicationStateLimit(t *testing.T) {
	for _, limit := range []int{-1, 0, 1, 17} {
		report, err := spec.ExplorePublication(limit, false)
		if err == nil || report.States != max(0, limit) || len(report.Counterexample) != 0 {
			t.Fatalf("limit %d: %+v, %v", limit, report, err)
		}
		if (report.Transitions > 0) != (limit > 0) {
			t.Fatalf("limit %d: examined %d transitions", limit, report.Transitions)
		}
	}
}
